"""Rebuild and rerun the independent audit. Python 3.9+, C++20."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
os.chdir(here)
src = here.parent / "original/zf4"
baseline=(src/"search.cpp").read_bytes()
print("input SHA256",hashlib.sha256(baseline).hexdigest(),flush=True)
source=baseline.decode("utf-8").replace("\r\n","\n")
shim="""#include <bit>
#ifdef _MSC_VER
#define __builtin_popcount std::popcount
#define __builtin_ctz std::countr_zero
#endif
"""
(here/"portable.cpp").write_text(shim+source,encoding="utf-8")
old = ["++tested;","if(query>=0){"]
new = ["++tested; before_row(k,h);","after_row(m,c); if(query>=0){"]
for x,y in zip(old,new):
    if source.count(x)!=1:
        raise RuntimeError("original source changed")
    source=source.replace(x,y)
(here/"instrumented.inc").write_text(shim+source.split("int main(")[0],encoding="utf-8")

def build():
    targets=("portable","enumerate","degrees","realize","check_P","bipartite","bip_check")
    if shutil.which("g++") is not None:
        for part in targets:
            subprocess.run(["g++","-O3","-std=c++20",part+".cpp","-o",part+".exe"],check=True)
        return
    vcvars=Path(os.environ.get("VCVARS64","C:/Program Files/Microsoft Visual Studio/2022/Community/VC/Auxiliary/Build/vcvars64.bat"))
    if not vcvars.exists():
        raise FileNotFoundError("g++ not found. Set VCVARS64 to the path of vcvars64.bat")
    cmd='call "'+str(vcvars)+'" > nul'
    for target in targets:
        cmd+=' && cl /nologo /O2 /EHsc /std:c++20 /utf-8 '+target+'.cpp'
    subprocess.run(cmd,shell=True,check=True)

def run(name,args):
    env=dict(os.environ,PYTHONUTF8="1")
    with open(name,"w",encoding="utf-8") as f:
        p=subprocess.Popen(args,env=env,stdout=subprocess.PIPE,text=True,encoding="utf-8")
        for line in p.stdout:
            print(line,end="",flush=True)
            f.write(line)
            f.flush()
        if p.wait():
            raise RuntimeError("failed: "+str(args))

if __name__=="__main__":
    maximum, original = (sys.argv[1:3] if len(sys.argv)>=3 else ("12","10"))
    build()
    run("independent.log",[str(here/"degrees.exe")])
    local=(here/"independent_large.txt").read_text().splitlines()
    external=(here.parent/"proof/bounds/large.txt").read_text().splitlines()
    if sorted(local)!=sorted(external):
        raise ArithmeticError("candidate degree sequence lists disagree")
    print("All degree sequences agree, including q_min.",flush=True)
    run("realize.log",[str(here/"realize.exe"),"14"])
    run("realize13.log",[str(here/"realize.exe"),"13"])
    run("check_P.log",[str(here/"check_P.exe")])
    run("checks.log",[sys.executable,str(src/"check.py"),str(here/"portable.exe")])
    run("enumeration.log",[str(here/"enumerate.exe"),maximum,original])
    run("baseline.log",[str(here/"portable.exe"),"10"])
    for stem,name in [("baseline","search_results.txt"),("checks","audit.txt")]:
        get=lambda p: [x.rstrip() for x in p.read_text(encoding="utf-8").splitlines()]
        if get(here/(stem+".log"))!=get(src/name):
            raise RuntimeError("baseline mismatch "+stem)
    print("Baseline and audit transcripts matched.",flush=True)
    profiles=here.parent/"components"
    run("layers.log",[sys.executable,"check_layers.py",maximum,str(profiles)])
    if int(original)>=10:
        run("centers.log",[sys.executable,"centers.py"])
    for n in [45,51]:
        run(f"check{n}.txt",[sys.executable,f"check{n}.py"])
    run("bipartite.log",[str(here/"bipartite.exe")])
    run("bip_check.log",[str(here/"bip_check.exe")])
    run("bip_samples.log",[sys.executable,"bip_samples.py"])
