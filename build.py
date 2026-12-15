"""Isolated CPU rebuild, audit, and optional Lean kernel replay for the WL transfer theorem.
Usage: python -B build.py [--project path/to/Mathlib/project] [--lean path/to/lean]
No git, network, existing WL oleans or write access to the dependency project needed.
"""
from pathlib import Path
import argparse, concurrent.futures as cf, hashlib, os, json, re, shutil, subprocess, tempfile, time

ROOT = Path(__file__).resolve().parent
PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
REV = "8899d72f92c8bb5c920b1dda147e8d20d5e1f10e"
TRUSTED = {"propext", "Classical.choice", "Quot.sound"}

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def digest(b):
    return hashlib.sha256(b).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=ROOT)
    parser.add_argument("--lean", type=Path, default=None)
    parser.add_argument("--jobs", type=int, default=4, help="parallel Lean processes")
    parser.add_argument("--temp", type=Path, help="directory for a fresh temporary build")
    parser.add_argument("--replay", action="store_true", help="also run the Lean kernel replay tool")
    parser.add_argument("--exporter", type=Path, help="path to the lean4export executable")
    parser.add_argument("--output", type=Path, default=ROOT/"review.ndjson", help="where to create a new export file")
    opts = parser.parse_args()
    if opts.jobs < 1:
        parser.error("jobs must be positive")
    if opts.lean is None:
        if shutil.which("elan"):
            opts.lean = Path(subprocess.check_output(["elan","which","lean"],cwd=ROOT,encoding="utf-8").strip())
        else:
            opts.lean = Path(shutil.which("lean") or "lean")
    lean = opts.lean.resolve(strict=True)
    checker = lean.with_name("leanchecker"+lean.suffix)
    if opts.replay: require(checker.is_file(), "leanchecker not installed with this Lean")
    project = opts.project.resolve()
    mf = json.loads((project/"lake-manifest.json").read_text(encoding="utf-8-sig"))
    pkgs = {p["name"]:p for p in mf["packages"]}
    require(pkgs["mathlib"]["rev"] == PIN, "Mathlib manifest does not match v4.33.1")
    dep = [project/mf["packagesDir"]/m/".lake/build/lib/lean" for m in pkgs]
    dep = [d for d in dep if d.is_dir()]
    require(any((d/"Mathlib.olean").is_file() for d in dep), "Build the pinned dependencies first")
    up = json.loads((ROOT/"upstream.json").read_text(encoding="utf-8"))
    require(up["commit"] == REV and len(up["sha256"]) == 39, "upstream snapshot mismatch")
    paths = sorted([p.relative_to(ROOT) for p in ROOT.glob("*.lean")] + [Path(s) for s in up["sha256"]])
    require(all(not p.is_absolute() and ".." not in p.parts for p in paths), "unsafe path in manifest")
    sources = {p:(ROOT/p).read_bytes() for p in paths}
    for p,h in up["sha256"].items():
        require(digest(sources[Path(p)]) == h, f"Upstream mismatch: {p}")
    modules = {".".join(p.with_suffix("").parts):p for p in paths}
    require(not any((d/p.with_suffix(".olean")).exists() for p in paths for d in dep), "dependency shadowing")
    graph = {}
    for m,p in modules.items():
        txt = sources[p].decode("utf-8-sig")
        imp = re.findall(r"^(?:(?:public|meta|all|private)\s+)*import\s+([\w.]+)",txt,re.M)
        graph[m] = set(imp) & modules.keys()
        require(not re.search(r'^\s*(?:axiom|unsafe|sorry|admit|native_decide)\b',txt,re.M), f"check {m}")
    audited = re.findall(r"^#print axioms (WLCert\.\w+(?:\.\w+)*)",sources[Path("Audit.lean")].decode(),re.M)
    require(len(set(audited)) == 26 and "WLCert.sharp_rs_transfer" in audited,"incomplete audit list")
    reviews=["Review.accurate_threshold", "Review.lower_witness"]
    require(len(modules)==54 and "ReviewSolution" in modules,"missing modules")
    log = ["Pinned upstream "+REV+" (39 files checked against upstream.json)",
           "Mathlib manifest "+PIN,"Project imports restricted to this build and dependency builds."]
    log.extend(f"sha256 {digest(data)} {p.as_posix()}" for p,data in sources.items())
    t0=time.monotonic()
    with tempfile.TemporaryDirectory(prefix="wl-clean-",dir=opts.temp) as tempname:
        temp=Path(tempname).resolve()
        src=temp/"src"
        obj=temp/"obj"
        obj.mkdir()
        for p, data in sources.items():
            (src/p).parent.mkdir(parents=True,exist_ok=True)
            (src/p).write_bytes(data)
            (obj/p).parent.mkdir(parents=True,exist_ok=True)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[obj]+dep)),LEAN_NUM_THREADS="3")
        def call(binfile,*args):
            t=time.monotonic()
            proc=subprocess.run([binfile,*args],cwd=src,env=env,capture_output=True,
                                encoding="utf-8",errors="replace",timeout=720)
            out=(proc.stdout+proc.stderr).strip()
            label=" ".join([binfile.name,*map(str,args)]).replace(str(obj),"<obj>")
            msg=f"{label}  exit={proc.returncode}  {time.monotonic()-t:.2f}s"
            print(msg,flush=True)
            if proc.returncode:
                raise RuntimeError(msg+"\n"+out)
            return msg+"\n"+out
        version=call(lean,"--version")
        require("version 4.33.1," in version, "expected Lean 4.33.1")
        log.append(version)
        def compile_one(m):
            p=modules[m]
            return call(lean,"-DwarningAsError=true","-o",obj/p.with_suffix(".olean"),p)
        done=set()
        todo=set(modules)
        running={}
        audit=""
        with cf.ThreadPoolExecutor(max_workers=opts.jobs) as pool:
            while todo or running:
                for m in sorted(todo):
                    if graph[m]<=done:
                        running[pool.submit(compile_one,m)]=m
                        todo.remove(m)
                require(running, "dependency cycle")
                for job in cf.wait(running,return_when=cf.FIRST_COMPLETED)[0]:
                    m=running.pop(job)
                    report=job.result()
                    log.append(report)
                    if m in ("Audit","ReviewSolution"):audit+=report+"\n"
                    done.add(m)
        audited.extend(reviews)
        for name in audited:
            match=re.search("'"+re.escape(name)+r"' depends on axioms:\s*\[([^\]]*)\]",audit)
            require(match and set(x.strip() for x in match[1].split(","))<=TRUSTED,"axiom audit failed: "+name)
        print(f"PASS {len(done)} source builds and {len(audited)} axiom reports",flush=True)
        # leanchecker uses the same Lean kernel. Replay only the selected project modules.
        local = [m for m in sorted(done) if "." not in m]
        upstream = [m for m in sorted(done) if "." in m]
        for group,size in ([(local,2),(upstream,6)] if opts.replay else []):
            for i in range(0,len(group),size):
                batch=group[i:i+size]
                replay=call(checker,"--verbose",*batch)
                for m in batch:
                    require(re.search(r"^replaying "+re.escape(m)+r"$",replay,re.M), "incomplete replay "+m)
                log.append(replay)
        require(all((ROOT/p).read_bytes()==b for p,b in sources.items()), "source changed during build")
        if opts.exporter:
            outpath=opts.output.resolve()
            with outpath.open("xb") as fp:
                subprocess.run([str(opts.exporter.resolve(strict=True)),"ReviewSolution","--","WLCert.sharp_rs_transfer",*reviews],
                               stdout=fp,cwd=src,env=env,check=True,timeout=900)
            with outpath.open("rb") as fp:
                log.append("export sha256 "+hashlib.file_digest(fp,"sha256").hexdigest())
    result=f"PASS {len(done)} modules rebuilt, {len(audited)} axiom reports, {len(done) if opts.replay else 0} kernel replays. {time.monotonic()-t0:.2f}s"
    log.append(result)
    (ROOT/"audit.txt").write_text("\n".join(log)+"\n",encoding="utf-8")
    print(result,flush=True)

if __name__=="__main__":
    main()
