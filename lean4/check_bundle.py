"""Offline integrity and consistency checks. No compiler or kernel is invoked."""
from collections import Counter
import hashlib
import lzma
from pathlib import Path
import re
from audit_export import inspect
from seal import read, payload
from verify_remote import allowed, commands, data, digest, inventory, logs, pin, probes, require


def check():
    files = {}
    for row in Path("SHA256SUMS").read_text().splitlines():
        sha, name = row.split("  ", 1)
        require(re.fullmatch("[0-9a-f]{64}", sha) and name not in files, row)
        files[name] = sha
    actual = set()
    for p in Path(".").rglob("*"):
        if p.parts[0] == ".lake":
            continue
        require(not p.is_symlink(), p)
        if p.is_file() and str(p) != "SHA256SUMS":
            actual.add(str(p))
    require(actual == set(files), actual ^ set(files))
    for name, sha in files.items():
        require(digest(name) == sha, name)
    v = read("verification.json")
    require(v["files_sha256"] == payload() == {k: h for k, h in files.items()
                                                if k != "verification.json"}, "report hashes")
    require(v["paper_complete"] is False and v["strictness_from_couplings"] is False, "scope")
    require(v["authors"] == ["Qian Peng", "Peiwei Wu"] and
            v["corresponding_author"] == "Qian Peng <qianpeng@student.unimelb.edu.au>", "credits")
    refs = {line.split()[1]: line.split()[0] for line in Path("reference/manuscript.sha256").read_text().splitlines()}
    require(refs == v["reference_sha256"] and refs["main.tex"] == v["manuscript_tex_sha256"]
            and refs["verify.py"] == digest("reference/verify.py"), "reference")
    decls, modules, inputs = inventory()
    targets = sorted(decls)
    require(inputs == read(logs/"inputs.json"), "build inputs")
    require(decls == read(logs/"declarations.json") == v["export_roots"], "roots")
    require(v["equality_result"] == "SurfaceGap.couplingObstruction" in targets, "obstruction")
    require(targets == (logs/"targets.txt").read_text().splitlines(), "target order")
    require(len(targets) == v["named_roots"] == v["axiom_reports"], "counts")
    for name, src in probes(targets).items():
        require((logs/name).read_text() == src, name)
    stages = read(logs/"stages.json")
    require(stages == v["stages"] and list(stages) == list(commands(targets)), "run")
    for k, cmd in commands(targets).items():
        require(stages[k]["exit_code"] == 0 and stages[k]["command"] == cmd, k)
        require(not re.search(r"warning:|error:|unknown identifier|kernel rejects",
                              (logs/(k+".log")).read_text(), re.I), k)
    env = read(logs/"environment.json")
    require(env == v["runtime"] and env["packages"]["mathlib"] == pin, "environment")
    require(env["packages"] == {p["name"]: p["rev"] for p in read("lake-manifest.json")["packages"]},
            "dependency revisions")
    require(v["lean_version"] == (logs/"version.log").read_text().strip()
            and "version 4.35.0," in v["lean_version"], "Lean")
    build = (logs/"build.log").read_text()
    require("Build completed successfully" in build and
            sorted(re.findall(r"Built (SurfaceGap[.\w]*) ", build)) == modules, "build")
    require(sorted(re.findall(r"^replaying (.+)$", (logs/"olean.log").read_text(), re.M))
            == modules == v["modules_replayed"], "replay")
    require(re.findall(r"^SurfaceGap\.\w+", (logs/"statements.log").read_text(), re.M)
            == targets, "statement order")
    ax = (logs/"axioms.log").read_text()
    pat = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
    rows = pat.findall(ax)
    require(not pat.sub("", ax).strip() and [n for n, _ in rows] == targets, "axiom coverage")
    deps = {n: sorted(a.strip() for a in s.split(",") if a.strip()) for n, s in rows}
    require(deps == read(logs/"dependencies.json") == v["declaration_dependencies"] and
            set().union(*deps.values()) == allowed, "root axiom lists")
    archive = Path(str(data) + ".xz")
    require(not data.exists() and digest(archive) == v["compressed_sha256"] and
            archive.stat().st_size == v["compressed_bytes"], "archive")
    serialization = read(logs/"serialization.json")
    original = hashlib.sha256()
    field = re.compile(rb'("[a-zA-Z_0-9]+"): (?=[0-9])')
    records = 0
    h = hashlib.sha256()
    size = 0
    with lzma.open(archive) as f:
        for block in f:
            records += 1
            original.update(field.sub(rb'\1:', block))
            size += len(block)
            h.update(block)
    require(records == serialization["records"] and serialization["identical_json_values"] is True
            and original.hexdigest() == serialization["exporter_sha256"]
            and h.hexdigest() == serialization["replay_sha256"], "serialization")
    require(h.hexdigest() == v["export_sha256"] == v["roundtrip_sha256"] and
            size == v["export_bytes"], "stream digest")
    for key, sha in (("compressed", digest(archive)), ("roundtrip", h.hexdigest()), ("export", h.hexdigest())):
        require((logs/(key+".sha256")).read_text().split()[0] == sha, key)
    meta, kinds = inspect(lzma.open(archive))
    require(meta == v["export_metadata"] and meta["exporter"] == dict(name="lean4export", version="3.1.0"),
            "exporter")
    require(Counter(kinds.values()) == v["export_kinds"] and len(kinds) == v["export_declarations"],
            "declarations")
    for n in targets:
        require(kinds[n] == {"theorem": "thm", "def": "def"}[decls[n]["kind"]], n)
    opaques = sorted(n for n, k in kinds.items() if k == "opaque")
    require(opaques == v["dependency_opaques"] == read(logs/"dependency_opaques.json")
            and all("SurfaceGap" not in n for n in opaques), "opaque declarations")
    require({n for n, k in kinds.items() if k == "axiom"} == allowed == set(v["export_axioms"])
            == set(v["axiom_allowlist"]), "export axioms")
    cfg = read("nanoda_config.json")
    require(cfg["unpermitted_axiom_hard_error"] is True and not cfg.get("unsafe_permit_all_axioms")
            and cfg["export_file_path"] == str(data) and sorted(cfg["permitted_axioms"]) == sorted(allowed),
            "axiom policy")
    nano = (logs/"nanoda.log").read_text()
    require("Checked %d declarations with no errors" % len(kinds) in nano and
            set(re.findall(r"^axiom ([\w.]+?)(?= |\.\{)", nano, re.M)) == allowed, "Nanoda")
    require("Lean default kernel accepts the solution" in (logs/"leanchecker-paranoid.log").read_text(),
            "paranoid replay")
    require("All 49085 finite cases passed in 25 groups." in (logs/"companion.log").read_text(), "companion")
    print("Verified", len(files), "files,", len(targets), "roots,", len(kinds), "declarations.")


if __name__ == "__main__":
    check()
