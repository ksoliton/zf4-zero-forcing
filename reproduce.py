"""Recompute the ZF4 certificates. Python 3.10+, standard library and C++20."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys
from time import perf_counter

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / "build"
PY = sys.executable
WIN = os.name == "nt"

def require(condition, details):
    if not condition:
        raise ArithmeticError(details)

def digest(file):
    # Make certificates portable between LF and CRLF working trees.
    h = sha256()
    with open(file, "rb") as f:
        for line in f:
            h.update(line.replace(b"\r\n",b"\n"))
    return h.hexdigest()

def command(cmd):
    return subprocess.run([str(x) for x in cmd], cwd=BUILD, check=True,
                          text=True, encoding="utf-8", stdout=subprocess.PIPE,
                          env=dict(os.environ,PYTHONUTF8="1")).stdout

def run(log, *cmd):
    print("Running", Path(cmd[0]).name, *cmd[1:], flush=True)
    text=command(cmd)
    (BUILD/log).write_text(text,encoding="utf-8")
    print("\n".join(text.splitlines()[-2:]),flush=True)
    return text

def binary(name):
    return BUILD/(name+".exe" if WIN else name)

def build(spec):
    cc=shutil.which("g++") or shutil.which("clang++")
    if cc:
        for name,src,flags in spec:
            subprocess.run([cc,"-std=c++20","-O3",*["-D"+f for f in flags],
                            str(ROOT/src),"-o",str(binary(name))],check=True,cwd=BUILD)
        return
    if not WIN:
        raise FileNotFoundError("Use g++ or clang++ with C++20 support.")
    commands=[]
    if not shutil.which("cl"):
        path=Path(os.environ.get("VCVARS64","C:/Program Files/Microsoft Visual Studio/2022/Community/VC/Auxiliary/Build/vcvars64.bat"))
        if not path.is_file():
            raise FileNotFoundError("Set VCVARS64 or use an MSVC developer prompt.")
        commands.append('call "'+str(path)+'" >nul')
    for name,src,flags in spec:
        commands.append('cl /nologo /std:c++20 /EHsc /utf-8 /O2 '+
                        ''.join('/D'+f+' ' for f in flags)+
                        f'/Fe{name}.exe /Fo{name}.obj "../{src}"')
    subprocess.run(" && ".join(commands),shell=True,cwd=BUILD,check=True)

def small():
    run("catalog.log",binary("catalog"),2,12)
    for line in (ROOT/"components/expected.sha256").read_text(encoding="ascii").splitlines():
        key,name=line.split()
        if name.startswith("profiles"):
            require(digest(BUILD/name)==key,name)
    run("small.log",PY,ROOT/"proof/small.py",BUILD)

def direct(k,jobs):
    scan=k==13
    def call(index):
        args=[binary("scan"),13,51] if scan else [binary("focus"),k]
        return command(args+[index,jobs])
    label=("scan" if scan else "focus")+str(k)
    print(f"Starting {label} in {jobs} shards.",flush=True)
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        answers=list(ex.map(call,range(jobs)))
    rows=[]
    for index,text in enumerate(answers):
        # Any graph satisfying the tested inequalities produces an extra row.
        fields=text.strip().split()
        require(len(text.splitlines())==1 and fields[:2]==["summary",str(index)],text)
        rows.append([int(x) for x in fields[2:7 if scan else 5]])
    require(len({x[1 if scan else 0] for x in rows})==1,"inconsistent partitions")
    if scan:
        require(all(x[0:2]==[31,508515] for x in rows),rows)
        totals=tuple(sum(x[j] for x in rows) for j in (2,3,4))
        require(totals==(828694757,32958042,12472280),totals)
    else:
        require(rows[0][0]==532728 and
                sum(int(a.split()[5].split('/')[0]) for a in answers)==532728, rows)
        totals=tuple(sum(x[j] for x in rows) for j in (1,2))
        require(totals==({14:4669955,15:35093942}[k],0),totals)
    message=f"{label} totals {totals}, no qualifying graph."
    (BUILD/(label+".log")).write_text("".join(answers)+message+"\n",encoding="ascii")
    print(message,flush=True)

def pair_graphs():
    run("degree.txt",binary("degree"))
    require(digest(BUILD/"large.txt")==digest(ROOT/"proof/bounds/large.txt"),"degree lists")
    run("shadow.log",binary("shadow"),"large.txt","fastP.txt")
    require(digest(BUILD/"fastP.txt")==digest(ROOT/"proof/fastP.txt"),"pair graph table")
    run("inspect.log",PY,ROOT/"proof/inspect.py",BUILD/"fastP.txt")
    run("extra.log",PY,ROOT/"proof/bounds/extra.py",BUILD/"fastP.txt")

def degree_audit_checks():
    run("degree_audit.log",binary("degree_audit"),"--through","45","--json","degree_audit_45.json")
    run("k13_connected.log",binary("k13_connected"),"--through","45")
    run("classification45.log",PY,ROOT/"audit/classification45.py","--json",BUILD/"minimal45.json","--cores",BUILD/"cores11.txt")

def main():
    args=argparse.ArgumentParser()
    args.add_argument("--jobs",type=int,default=min(8,os.cpu_count() or 1))
    args.add_argument("--minimum",action="store_true",help="only the minimum, via the alternate proof")
    args.add_argument("--cross",action="store_true",help="also run the second proof, degree-audit certificate, and extra checks at 46..51")
    args.add_argument("--degree-audit",action="store_true",help="run the independent degree-sequence certificate, connected k=13 verifier, and n=45 classification check")
    a=args.parse_args()
    modes=sum(bool(x) for x in (a.minimum,a.cross,a.degree_audit))
    if a.jobs<1 or modes>1:
        raise ValueError("Use a positive job count and at most one mode flag (--minimum, --cross, or --degree-audit).")
    BUILD.mkdir(exist_ok=True)
    start=perf_counter()
    if a.degree_audit:
        build([("degree_audit","audit/degree_audit.cpp",[]),
               ("k13_connected","audit/k13_connected.cpp",[])])
        degree_audit_checks()
        print("Verified degree-sequence certificate (n<=45, mu=0), connected k=13 pair graphs, and 112 minimal classes.")
        print(f"elapsed_seconds={perf_counter()-start:.2f}")
        return
    spec=[("catalog","components/catalog.cpp",[])]
    if not a.minimum:
        spec += [("scan","components/catalog.cpp",["ZF_SCAN"]),("focus","components/focus.cpp",[]),
                 ("branches","proof/branches.cpp",[]),("minimal","search/minimal.cpp",[]),
                 ("eleven","search/eleven.cpp",[])]
    if a.minimum or a.cross:
        spec += [("degree","proof/bounds/degree.cpp",[]),("shadow","proof/shadow.cpp",[])]
    if a.cross:
        spec += [("bip","audit/bipartite.cpp",[]),("extension","search/extension.cpp",[]),
                 ("degree_audit","audit/degree_audit.cpp",[]),("k13_connected","audit/k13_connected.cpp",[])]
    build(spec)
    run("witness.log",PY,ROOT/"search/witness.py")
    run("forward.log",PY,ROOT/"audit/check45.py")
    small()
    if a.minimum or a.cross:
        pair_graphs()
    if not a.minimum:
        run("branches.log",binary("branches"),"--through-51")
        run("minimal.log",binary("minimal"))
        run("cores11.txt",binary("eleven"))
        run("classify.log",PY,ROOT/"search/classify.py",BUILD)
        for k in (13,14,15):
            direct(k,a.jobs)
    if a.cross:
        degree_audit_checks()
        run("bip.log",binary("bip"))
        require((BUILD/"bipartite_candidates.txt").stat().st_size==0,"bipartite survivors")
        run("extension.log",binary("extension"),"remaining.txt")
        require((BUILD/"remaining.txt").stat().st_size==0,"connected-P survivors")
    print("Verified f(4)=45." if a.minimum else
          "Verified f(4)=45, all 112 minimal examples and the maxima at orders 8..51.")
    print(f"elapsed_seconds={perf_counter()-start:.2f}")
if __name__=="__main__":
    main()
