"""Offline consistency checks for the archived SurfaceGap sources and export.

This reads the stored evidence. It neither runs Lean nor replays a kernel.
"""
from collections import Counter
from hashlib import sha256
import json
import lzma
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
BUNDLE = ROOT / "lean4"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, label):
    if not condition:
        raise SystemExit("FAIL " + label)


def read(name):
    return (BUNDLE / name).read_text(encoding="utf-8")


def load(name):
    return json.loads(read(name))


def check_files(report):
    sums = {path: digest for digest, path in
            (line.split("  ", 1) for line in read("SHA256SUMS").splitlines())}
    files = {p.relative_to(BUNDLE).as_posix() for p in BUNDLE.rglob("*") if p.is_file()}
    require(len(sums) == 53 and files == set(sums) | {"SHA256SUMS"}, "file inventory")
    for name, digest in sums.items():
        require(sha256((BUNDLE / name).read_bytes()).hexdigest() == digest, name)
    del sums["verification.json"]
    require(sums == report["files_sha256"], "report hashes")
    for name, digest in load("logs/inputs.json").items():
        require(sums[name] == digest, name)
    require((ROOT / "verify.py").read_bytes() == (BUNDLE / "reference/verify.py").read_bytes(),
            "finite verifier")
    require(sums["SurfaceGap.ndjson.xz"] == report["compressed_sha256"] ==
            read("logs/compressed.sha256").split()[0], "compressed export")
    print("PASS 53 file hashes and archived input hashes")


def check_sources(report):
    roots = {}
    modules = []
    for path in sorted(BUNDLE.glob("SurfaceGap*.lean")) + sorted((BUNDLE / "SurfaceGap").glob("*.lean")):
        module = ".".join(path.relative_to(BUNDLE).with_suffix("").parts)
        modules.append(module)
        source = path.read_text(encoding="utf-8")
        require(not re.search(r"\b(sorry|admit|axiom|native_decide)\b", source), module)
        for i, line in enumerate(source.splitlines(), 1):
            match = re.match(r"^(theorem|def) (\w+)", line)
            if match:
                kind, name = match.groups()
                roots["SurfaceGap." + name] = dict(module=module, line=i, kind=kind)
    require(len(modules) == 16 and sorted(modules) == sorted(report["modules_replayed"]),
            "module inventory")
    require(roots == report["export_roots"] == load("logs/declarations.json"), "source locations")
    require(len(roots) == report["named_roots"] == 72 and
            Counter(v["kind"] for v in roots.values()) == {"theorem": 63, "def": 9}, "root counts")
    targets = sorted(roots)
    require(targets == read("logs/targets.txt").splitlines(), "target list")
    stages = load("logs/stages.json")
    require(stages == report["stages"] and all(s["exit_code"] == 0 for s in stages.values()),
            "stage records")
    require(stages["export"]["command"] == ["lake", "env", "leanexport", "SurfaceGap", "--"] + targets,
            "export targets")
    build = read("logs/build.log")
    require("Build completed successfully" in build and
            sorted(re.findall(r"Built (SurfaceGap[.\w]*) ", build)) == sorted(modules), "build log")
    require(sorted(re.findall(r"^replaying (.+)$", read("logs/olean.log"), re.M)) == sorted(modules),
            "module replay log")
    require("Lean default kernel accepts the solution" in read("logs/leanchecker-paranoid.log"),
            "paranoid replay log")
    require(sorted(re.findall(r"^SurfaceGap\.\w+", read("logs/statements.log"), re.M)) == targets,
            "statement coverage")
    deps = {}
    for line in read("logs/axioms.log").splitlines():
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
        require(match, "axiom report format")
        name, values = match.groups()
        require(name not in deps, name)
        deps[name] = sorted(values.split(", ")) if values else []
    require(sorted(deps) == targets and set().union(*deps.values()) == ALLOWED and
            deps == report["declaration_dependencies"] == load("logs/dependencies.json"), "root axioms")
    require(report["paper_complete"] is False, "scope")
    print("PASS 16 modules, 63 theorems, 9 definitions, 72 statements and axiom reports")
    return roots


def check_export(report, roots):
    names = {0: ""}
    declarations = {}
    digest = sha256()
    size = 0

    def record(kind, item):
        name = names[item["name"]]
        require(name not in declarations, "duplicate declaration " + name)
        declarations[name] = kind

    with lzma.open(BUNDLE / "SurfaceGap.ndjson.xz") as stream:
        for i, line in enumerate(stream):
            digest.update(line)
            size += len(line)
            if line.startswith((b'{"ie":', b'{"il":')):
                continue
            node = json.loads(line)
            if i == 0:
                require(node["meta"] == report["export_metadata"], "export metadata")
            elif "in" in node:
                part = node.get("str", node.get("num"))
                parent = names[part["pre"]]
                names[node["in"]] = (parent + "." if parent else "") + str(part.get("str", part.get("i")))
            elif "inductive" in node:
                for kind in ("types", "ctors", "recs"):
                    for item in node["inductive"][kind]:
                        record(kind, item)
            elif "ie" not in node and "il" not in node:
                (kind, item), = node.items()
                require(kind in {"def", "thm", "opaque", "axiom", "quot"}, "unknown export node")
                record(kind, item)
    require(size == report["export_bytes"] and digest.hexdigest() == report["export_sha256"] ==
            report["roundtrip_sha256"] == read("logs/export.sha256").split()[0] ==
            read("logs/roundtrip.sha256").split()[0], "decompressed export")
    require(len(declarations) == report["export_declarations"] == 34603 and
            Counter(declarations.values()) == report["export_kinds"], "declaration counts")
    for name, info in roots.items():
        require(declarations[name] == {"theorem": "thm", "def": "def"}[info["kind"]], name)
    config = load("nanoda_config.json")
    require(set(config["permitted_axioms"]) == ALLOWED and config["unpermitted_axiom_hard_error"]
            and not config.get("unsafe_permit_all_axioms"), "Nanoda configuration")
    require({n for n, k in declarations.items() if k == "axiom"} == ALLOWED ==
            set(report["export_axioms"]), "export axioms")
    nano = read("logs/nanoda.log")
    require("Checked 34603 declarations with no errors" in nano and
            set(re.findall(r"^axiom ([\w.]+?)(?= |\.\{)", nano, re.M)) == ALLOWED, "Nanoda log")
    print("PASS decompressed SHA-256 " + digest.hexdigest())
    print("PASS 34,603 declarations including dependencies, 72 roots, only " + ", ".join(sorted(ALLOWED)))
    print("PASS archived build and replay records checked offline. No fresh kernel replay.")


if __name__ == "__main__":
    report = load("verification.json")
    check_files(report)
    check_export(report, check_sources(report))
