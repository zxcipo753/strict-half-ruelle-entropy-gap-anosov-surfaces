"""Read gate artifacts and independently count declarations in the full export."""
import json,re
from collections import Counter
from pathlib import Path
from verify_remote import inventory, data, logs, allowed, require, put, digest, probes, commands

def inspect(stream=None):
    tree={0:""}
    kinds={}
    def record(kind,decl):
        name=tree[decl["name"]]
        require(name not in kinds,name)
        kinds[name]=kind
    # lean4export writes one JSON object per node. Expression and universe
    # nodes have no role in counting declarations, but both kernels replay them.
    with (data.open("rb") if stream is None else stream) as f:
        meta=json.loads(next(f))["meta"]
        for ln in f:
            if ln.startswith((b'{"ie":',b'{"il":',b'{"app":',b'{"forallE":',b'{"const":',b'{"bvar":')):
                continue
            obj=json.loads(ln)
            if "ie" in obj or "il" in obj:
                continue
            if "in" in obj:
                part=obj.get("str",obj.get("num"))
                parent=tree[part["pre"]]
                tree[obj["in"]]=(parent+"." if parent else "")+str(part.get("str",part.get("i")))
            elif "inductive" in obj:
                for category in ("types","ctors","recs"):
                    for item in obj["inductive"][category]:
                        record(category,item)
            else:
                (key,decl),=obj.items()
                require(key in ("def","opaque","axiom","thm","quot"),key)
                record(key,decl)
    return meta,kinds

def audit():
    decls,modules,inputs=inventory()
    targets=sorted(decls)
    stages=json.loads((logs/"stages.json").read_text())
    require(json.loads((logs/"inputs.json").read_text())==inputs,"source drift")
    require(json.loads((logs/"declarations.json").read_text())==decls,"declaration inventory")
    require((logs/"targets.txt").read_text().splitlines()==targets,"target list")
    require(list(stages)==list(commands(targets)), "stage coverage")
    for stage,cmd in commands(targets).items():
        require(stages[stage]["command"]==cmd, stage)
    for name,src in probes(targets).items():
        require((logs/name).read_text()==src, name)
    require("version 4.35.0," in (logs/"version.log").read_text(), "version")
    require(stages["export"]["command"]==["lake","env","leanexport","SurfaceGap","--",*targets],"actual roots")
    for stage in ["version","build","olean","axioms","statements","export",
                  "leanchecker-paranoid","nanoda"]:
        require(stages[stage]["exit_code"]==0,stage)
        txt=(logs/(stage+".log")).read_text()
        require(not re.search(r"(warning:|error:|unknown identifier|kernel rejects)",txt,re.I),stage)
    build=(logs/"build.log").read_text()
    require("Build completed successfully" in build,"build")
    require(sorted(re.findall(r"Built (SurfaceGap[.\w]*) ",build))==modules,"fresh build")
    replay=(logs/"olean.log").read_text()
    require(sorted(re.findall(r"^replaying (.+)$",replay,re.M))==modules,"module replay")
    for check in ("leanchecker-paranoid",):
        require("Lean default kernel accepts the solution" in (logs/(check+".log")).read_text(),check)
    axlog=(logs/"axioms.log").read_text()
    pat=re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
    parsed=pat.findall(axlog)
    require(not pat.sub("",axlog).strip(),"unparsed axiom reports")
    require([name for name,ax in parsed]==targets,"axiom order")
    require(sorted(name for name,ax in parsed)==targets,"axiom coverage")
    deps={n:sorted(a.strip() for a in ax.split(",") if a.strip()) for n,ax in parsed}
    require(all(set(aa)<=allowed for aa in deps.values()),"unexpected dependencies")
    put(logs/"dependencies.json",deps)
    st=(logs/"statements.log").read_text()
    require(re.findall(r"^SurfaceGap\.\w+",st,re.M)==targets, "statement coverage")
    for t in targets:
        require(re.search("^"+re.escape(t)+r"(?=[.\s:])",st,re.M),t)
    conf=json.loads(Path("nanoda_config.json").read_text())
    require(set(conf["permitted_axioms"])==allowed and conf["unpermitted_axiom_hard_error"]
            and not conf.get("unsafe_permit_all_axioms") and conf["export_file_path"]==str(data),"nanoda config")
    sha=digest(data)
    require((logs/"export.sha256").read_text().strip()==sha+"  "+str(data),"export checksum")
    meta,kinds=inspect()
    require(meta["exporter"]==dict(name="lean4export",version="3.1.0"),meta)
    for n,info in decls.items():
        expected={"theorem":{"thm"},"lemma":{"thm"},"instance":{"thm","def"},
                  "def":{"def"},"abbrev":{"def"}}[info["kind"]]
        require(kinds.get(n) in expected,(n,kinds.get(n)))
    axs={n for n,k in kinds.items() if k=="axiom"}
    require(axs==allowed,axs)
    nano=(logs/"nanoda.log").read_text()
    require("Checked "+str(len(kinds))+" declarations with no errors" in nano,"nanoda count")
    require(set(re.findall(r"^axiom ([\w.]+?)(?= |\.\{)",nano,re.M))==axs,"nanoda axioms")
    hashes={line.split()[1]:line.split()[0] for line in Path("reference/manuscript.sha256").read_text().splitlines()}
    require(digest("reference/verify.py")==hashes["verify.py"],"reference verifier")
    require(stages["companion"]["exit_code"]==0 and "All 49085 finite cases passed in 25 groups." in (logs/"companion.log").read_text(),"companion")
    require(set().union(*deps.values())==allowed,"axiom union")
    result=dict(title="A strict half-Ruelle entropy gap on closed Anosov surfaces",
      doi="10.5281/zenodo.25680541",paper_complete=False,scope="SCOPE.md",
      reference_sha256=hashes,companion="PASS (49085 finite cases in 25 groups)",
      gate="4/4 PASS",manuscript_tex_sha256=hashes["main.tex"],cold_project_build=True,dependencies_cached=True,
      environment="logs/environment.json",commands_and_exit_codes="logs/stages.json",
      checks={"build":"PASS","olean":"PASS","leanchecker-paranoid":"PASS","nanoda":"PASS"},
      gate_logs=["logs/"+k+".log" for k in ("build","olean","leanchecker-paranoid","nanoda")],
      warning_count=0,modules_replayed=modules,named_roots=len(targets),
      source_kinds=Counter(i["kind"] for i in decls.values()),axiom_reports=len(parsed),
      exported_root_kinds=Counter(kinds[t] for t in targets),
      axiom_allowlist=sorted(allowed),export_axioms=sorted(axs),
      project_axiom_count=0,warning_as_error=True,
      sorry_count=0,admit_count=0,custom_axioms=[],native_decide_count=0,
      export_metadata=meta,export_bytes=data.stat().st_size,export_sha256=sha,
      export_declarations=len(kinds),export_kinds=Counter(kinds.values()))
    put("verification.json",result)
    print("Audited",len(targets),"roots and",len(kinds),"declarations")

if __name__=="__main__":
    audit()
