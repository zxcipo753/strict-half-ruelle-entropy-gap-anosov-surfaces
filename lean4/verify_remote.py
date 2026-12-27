"""Record a clean project build, root probes and kernel replays on Linux."""
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess as sp
from datetime import datetime, timezone
from pathlib import Path

logs = Path("logs")
data = Path("SurfaceGap.ndjson")
allowed = {"propext", "Classical.choice", "Quot.sound"}
pin = "56a005855ea17e0b0958f73ec801ae140b0a1679"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def put(file, obj):
    Path(file).write_text(json.dumps(obj, indent=2, ensure_ascii=False) + "\n")


def digest(file):
    h = hashlib.sha256()
    with Path(file).open("rb") as stream:
        for chunk in iter(lambda: stream.read(1048576), b""):
            h.update(chunk)
    return h.hexdigest()


def inventory():
    sources = [Path("SurfaceGap.lean")] + sorted(Path("SurfaceGap").glob("*.lean"))
    files = [str(p) for p in sources] + [
        "lean-toolchain", "lakefile.toml", "lake-manifest.json", "nanoda_config.json",
        "verify_remote.sh", "verify_remote.py", "reference/verify.py", "reference/manuscript.sha256"]
    modules, decls = [], {}
    for p in sources:
        module = ".".join(p.with_suffix("").parts)
        modules.append(module)
        src = p.read_text()
        require(not re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|opaque|native_decide|extern|"
                              r"implemented_by|ofReduceBool|ofReduceNat|run_tac|run_cmd|set_option)\b"
                              r"|decide\s*\+native", src), p)
        for i, line in enumerate(src.splitlines(), 1):
            match = re.match(r"^(theorem|def) (\w+)\b", line)
            if match:
                name = "SurfaceGap." + match[2]
                require(name not in decls, name)
                decls[name] = dict(module=module, line=i, kind=match[1])
    require(len(modules) == 16 and len(decls) == 72, "source inventory")
    return decls, sorted(modules), {f: digest(f) for f in sorted(files)}


def probes(targets):
    return {name: "module\nimport SurfaceGap\n\n" + "".join(cmd + " " + t + "\n" for t in targets)
            for name, cmd in (("Audit.lean", "#print axioms"), ("Statements.lean", "#check"))}


def commands(targets):
    lean = ["lake", "env", "lean", "-j", "4", "-DwarningAsError=true",
            "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
    return {
        "version": ["lean", "--version"],
        "build": ["lake", "--wfail", "build"],
        "axioms": lean + ["logs/Audit.lean"],
        "statements": lean + ["logs/Statements.lean"],
        "olean": ["lake", "env", "leanchecker", "--verbose", "SurfaceGap"],
        "export": ["lake", "env", "leanexport", "SurfaceGap", "--", *targets],
        "leanchecker-paranoid": ["lake", "env", "leanchecker-paranoid", "--from-export", str(data)],
        "nanoda": ["nanoda_bin", "nanoda_config.json"],
        "companion": ["python3", "-I", "-B", "reference/verify.py"]}


def metadata():
    require(platform.system() == "Linux", "Linux required")
    packages = {}
    for pkg in json.loads(Path("lake-manifest.json").read_text())["packages"]:
        name = pkg["name"]
        rev = sp.check_output(["git", "-C", ".lake/packages/" + name, "rev-parse", "HEAD"],
                              text=True).strip()
        require(rev == pkg["rev"], name)
        packages[name] = rev
    require(packages["mathlib"] == pin, "mathlib revision")
    tools = ["lean", "lake", "leanchecker", "leanexport", "leanchecker-paranoid", "nanoda_bin"]
    threads = {key: int(os.environ[key]) for key in
               ("LEAN_NUM_THREADS", "LAKE_JOBS", "RAYON_NUM_THREADS")}
    require(set(threads.values()) == {4}, "thread limits")
    return dict(platform="Linux " + platform.machine(), python=platform.python_version(),
                packages=packages, threads=threads, tools_sha256={t: digest(shutil.which(t)) for t in tools})


def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def space_fields():
    """Separate field names from values and verify the JSON objects before replay."""
    raw = digest(data)
    dest = data.with_suffix(".tmp")
    field = re.compile(rb'("[a-zA-Z_0-9]+"):(?=[0-9])')
    count = 0
    with data.open("rb") as src, dest.open("xb") as out:
        for line in src:
            spaced = field.sub(rb'\1: ', line)
            require(json.loads(line) == json.loads(spaced), "JSON value changed")
            out.write(spaced)
            count += 1
    dest.replace(data)
    put(logs/"serialization.json", dict(exporter_sha256=raw, records=count,
        operation="Add one space after each numeric field separator before both kernel replays.",
        identical_json_values=True, replay_sha256=digest(data)))


def main():
    require(not Path(".lake/build").exists() and not data.exists(), "use a fresh project tree")
    logs.mkdir()
    decls, _, inputs = inventory()
    targets = sorted(decls)
    put(logs / "environment.json", metadata())
    put(logs / "inputs.json", inputs)
    put(logs / "declarations.json", decls)
    (logs / "targets.txt").write_text("".join(t + "\n" for t in targets))
    for name, text in probes(targets).items():
        (logs / name).write_text(text)
    stages = {}
    for key, cmd in commands(targets).items():
        start = now()
        print(start, key, flush=True)
        with (logs / (key + ".log")).open("wb") as log:
            if key == "export":
                with data.open("xb") as stream:
                    code = sp.call(cmd, stdout=stream, stderr=log)
            else:
                code = sp.call(cmd, stdout=log, stderr=sp.STDOUT)
        stages[key] = dict(command=cmd, start=start, finish=now(), exit_code=code)
        put(logs / "stages.json", stages)
        require(code == 0, key)
        if key == "export":
            space_fields()
            sha = digest(data)
            (logs / "export.sha256").write_text(sha + "  " + str(data) + "\n")
        if key in ("leanchecker-paranoid", "nanoda"):
            require(digest(data) == sha, "kernel input drift")
    require(inventory()[2] == inputs, "source drift")
    require(metadata() == json.loads((logs / "environment.json").read_text()), "tool drift")


if __name__ == "__main__":
    main()
