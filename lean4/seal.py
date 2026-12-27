"""Bind all delivered sources, logs and compressed kernel input to the report."""
import json
from pathlib import Path
from verify_remote import digest, put, require, logs, data, inventory

def read(f):
    return json.loads(Path(f).read_text())

def payload():
    roots=["SurfaceGap.lean","lean-toolchain","lakefile.toml","lake-manifest.json","LICENSE",
           "README.md","SCOPE.md","nanoda_config.json","verify_remote.py","verify_remote.sh",
           "audit_export.py","seal.py","check_bundle.py",str(data)+".xz"]
    names=roots+[str(p) for d in ("logs","SurfaceGap","reference") for p in Path(d).rglob("*") if p.is_file()]
    return {k:digest(k) for k in sorted(names)}

def seal():
    v=read("verification.json")
    require(not data.exists(),"raw export remains")
    require(inventory()[2]==read(logs/"inputs.json"),"input drift")
    archive=Path(str(data)+".xz")
    import lzma
    from audit_export import inspect
    meta,kinds=inspect(lzma.open(archive))
    require(meta==v["export_metadata"] and len(kinds)==v["export_declarations"], "stream re-audit")
    op=sorted(n for n,k in kinds.items() if k=="opaque")
    require(len(op)==v["export_kinds"]["opaque"] and all("SurfaceGap" not in n for n in op), "opaque")
    put(logs/"dependency_opaques.json",op)
    v.update(project_opaque_count=0,dependency_opaques=op,manuscript=103,
             authors=["Qian Peng","Peiwei Wu"],
             corresponding_author="Qian Peng <qianpeng@student.unimelb.edu.au>",
             equality_result="SurfaceGap.couplingObstruction",
             strictness_from_couplings=False, uniform_surface_gap_verified=False,
             conditional_theorems=["SurfaceGap.strictMean","SurfaceGap.terminalSlope",
                "SurfaceGap.entropyMargin"],
             scope_note="For mean at most one half, the laws yield equality, a pair and an interval of deficient rise. The separate unguarded test forces mean one. The surface gap and fixed-width result remain outside the formalization.",
             limitations="SCOPE.md",declaration_dependencies=read(logs/"dependencies.json"),
             export_roots=read(logs/"declarations.json"))
    compressed=digest(archive)
    require((logs/"compressed.sha256").read_text().split()==[compressed,str(archive)],"compressed hash")
    require((logs/"roundtrip.sha256").read_text().split()[0]==v["export_sha256"],"roundtrip")
    v.update(serialization=read(logs/"serialization.json"),compressed_file=str(archive),compressed_sha256=compressed,compressed_bytes=archive.stat().st_size,
             raw_export_removed=True,roundtrip_sha256=v["export_sha256"],
             lean_version=(logs/"version.log").read_text().strip(),stages=read(logs/"stages.json"),
             runtime=read(logs/"environment.json"),files_sha256=payload(),
             manifest="SHA256SUMS includes verification.json and all files in files_sha256")
    put("verification.json",v)
    hs=dict(v["files_sha256"],**{"verification.json":digest("verification.json")})
    Path("SHA256SUMS").write_text("".join(hs[p]+"  "+p+"\n" for p in sorted(hs)))
    print("Sealed",len(hs),"files")

if __name__=="__main__":
    seal()
