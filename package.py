"""Package reviewed sources, certificates and transcripts. Binary executables are omitted."""
from pathlib import Path, PurePosixPath
from hashlib import sha256
from zipfile import ZipFile, ZIP_DEFLATED
import json, posixpath, re

root=Path(__file__).resolve().parent
def include(f):
    if not f.is_file() or f.suffix.lower() in {'.obj','.pyc','.exe','.pdb'}:return False
    rel=f.relative_to(root)
    if len(rel.parts)==1:return rel.name in ('REPORT.md','README.md','reproduce.py','package.py')
    top=rel.parts[0]
    if top=='build':
        return f.suffix=='.log' or f.name in ('minimal45.json','cores11.txt')
    return top in ('audit','components','search','original','proof','logs')

if __name__=='__main__':
    target=root/'ZF4_45.zip'
    entries={f.relative_to(root).as_posix():f for f in sorted(root.rglob('*')) if include(f)}
    if 'Verified f(4)=45, all 112 minimal examples' not in (root/'logs/full.log').read_text(encoding='utf-8-sig'):
        raise ArithmeticError('Complete the full run first.')
    for name,f in entries.items():
        if f.suffix=='.md':
            data=f.read_text(encoding='utf-8-sig')
            if data.count(chr(36))%2:raise ValueError(f)
            for dest in re.findall(r'\]\(([^)]+)\)',data):
                if dest.startswith(('https:','http:','#')):continue
                p=posixpath.normpath(posixpath.join(str(PurePosixPath(name).parent),dest.split('#')[0]))
                if p not in entries and not any(path.startswith(p+'/') for path in entries):
                    raise ValueError((name,dest))
    manifest=[]
    with ZipFile(target,'w',compression=ZIP_DEFLATED,compresslevel=5) as z:
        for name,f in entries.items():
            b=f.read_bytes()
            manifest.append(sha256(b).hexdigest()+'  '+name)
            z.writestr('ZF4/'+name,b)
        z.writestr('ZF4/SHA256SUMS','\n'.join(manifest)+'\n')
    with ZipFile(target) as z:
        for line in z.read('ZF4/SHA256SUMS').decode('utf-8').splitlines():
            digest,name=line.split('  ',1)
            if digest!=sha256(z.read('ZF4/'+name)).hexdigest():raise ArithmeticError(name)
        if len(json.loads(z.read('ZF4/build/minimal45.json'))['classes'])!=112:raise ValueError('incomplete')
    print('All relative Markdown links and',len(entries),'archived files checked.')
    print(target.name,target.stat().st_size,'bytes',sha256(target.read_bytes()).hexdigest())
