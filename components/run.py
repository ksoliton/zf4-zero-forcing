"""Build and run all calculations in this directory, or check cached results."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
WIN = os.name == 'nt'


def exe(name):
    return str(ROOT/(name+'.exe' if WIN else name))


def build():
    cc = shutil.which('g++') or shutil.which('clang++')
    if cc:
        for name, flags in [('catalog',[]), ('scan',['-DZF_SCAN']), ('focus',[])]:
            source='focus.cpp' if name=='focus' else 'catalog.cpp'
            subprocess.run([cc,'-O3','-std=c++20',*flags,source,'-o',exe(name)],
                           check=True)
        return
    if not WIN:
        raise RuntimeError("Use a C++20 compiler such as g++ or clang++.")
    setup = ''
    if not shutil.which('cl'):
        batch = Path(os.getenv('VCVARS64',
            'C:/Program Files/Microsoft Visual Studio/2022/Community/VC/Auxiliary/Build/vcvars64.bat'))
        if not batch.is_file():
            raise RuntimeError("Set VCVARS64 to vcvars64.bat or start in a developer prompt.")
        setup = f'call "{batch}" && '
    compile_cmd = 'cl /nologo /std:c++20 /O2 /EHsc /utf-8 catalog.cpp'
    subprocess.run(setup + compile_cmd + ' && ' + compile_cmd + ' /DZF_SCAN /Fescan.exe'
                   + ' && cl /nologo /std:c++20 /O2 /EHsc /utf-8 focus.cpp',
                   check=True, shell=True)


def run(log, *cmd):
    with subprocess.Popen(cmd,stdout=subprocess.PIPE,text=True) as child:
        with (ROOT/log).open('w',encoding='ascii') as f:
            for line in child.stdout:
                print(line, end='', flush=True)
                f.write(line)
        if child.wait():
            raise RuntimeError(f'Command failed {cmd!r}')


def verify():
    for line in (ROOT/'expected.sha256').read_text(encoding='ascii').splitlines():
        expected, name = line.split()
        digest = hashlib.sha256()
        with (ROOT/name).open('rb') as f:
            for row in f:
                digest.update(row.replace(b'\r\n',b'\n'))
        if digest.hexdigest()!=expected:
            raise RuntimeError(f'Digest mismatch in {name}')
    for k,counts in [(12,(62824516,4187835,1239665)),(13,(828694757,17679228,2882695))]:
        rows=(ROOT/f'scan{k}.log').read_text(encoding='ascii').splitlines()
        a,b,c=counts
        if f'total_records={a} small_p={b} cheap={c} exceptions=0' not in rows:
            raise RuntimeError(f'Unexpected scan result for k={k}')
    for k in (12,14,15):
        lines=(ROOT/f'focus{k}.log').read_text(encoding='ascii').splitlines()
        if 'All shards accounted for. Counts match the reference run.' not in lines:
            raise RuntimeError(f'Unexpected narrow search results for k={k}')
    print('Verified profile and result digests, scans and narrow search summaries.')


def main():
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    parser=argparse.ArgumentParser()
    parser.add_argument('--jobs',type=int,default=8)
    parser.add_argument('--cached',action='store_true')
    args=parser.parse_args()
    os.chdir(ROOT)
    if not args.cached:
        build()
        run('catalog_2_11.log',exe('catalog'),'2','11')
        run('catalog_12.log',exe('catalog'),'12','12')
        for k in ('12','13'):
            run(f'scan{k}.log',sys.executable,'scan.py',k,'--jobs',str(args.jobs))
        for k in ('12','14','15'):
            run(f'focus{k}.log',sys.executable,'focus.py',k,str(args.jobs))
        run('witness51.log',sys.executable,'witness51.py')
        run('tree.log',sys.executable,'tree.py')
    run('local.log',sys.executable,'local.py')
    run('frontier_k12_n52.log',sys.executable,'frontier.py')
    verify()


if __name__=='__main__':
    main()
