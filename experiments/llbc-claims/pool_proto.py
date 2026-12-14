import sys, re
from pathlib import Path
sys.path.insert(0, sys.argv[1] + '/cli')
from srbl_core import draft_bridge as db
P=Path('/home/truststaking/GitHub/rs-lending-xlm/verification/aeneas/lean/PoolAeneas')
funs=(P/'Funs.lean').read_text()
decls=db.declarations(funs)
names=sorted(set(re.findall(r"^namespace (\S+)", funs, re.M)), key=len, reverse=True)
aliases=db._aliases(decls,names)
by={n:(k,b) for n,k,b in decls}
root=sys.argv[2]
read=re.compile(r"(?<![\w.])storage\.read_state(?![\w.])"); write=re.compile(r"(?<![\w.])storage\.write_state(?![\w.])")
closure,pend=set(),[root]
while pend:
    n=pend.pop()
    if n in closure: continue
    closure.add(n); pend.extend(db._refs(db._body(by[n][1]),aliases)-closure)
reach={n for n in closure if by[n][0]=='def' and (read.search(db._body(by[n][1])) or write.search(db._body(by[n][1])))}
ch=True
while ch:
    ch=False
    for n in closure-reach:
        if by[n][0]=='def' and db._refs(db._body(by[n][1]),aliases)&reach: reach.add(n); ch=True
print('closure',len(closure)); print('reaching',sorted(reach))
nw=sum(len(write.findall(db._body(by[n][1]))) for n in closure); nr=sum(len(read.findall(db._body(by[n][1]))) for n in closure)
print('writes',nw,'reads',nr)

# --- emit
table=dict(reaching=sorted(reach), aliases=aliases, decls=by, get=read, put=write,
           pers=None, key=None, entry=None)
E='pool_soroban_sdk_aeneas_shim.Env'; K='types.pool.HubAssetKey'; V='types.pool.PoolStateRaw'
def copy(n):
    block=by[n][1]
    head,_,body=block.partition(':=')
    local=re.search(r"def\s*\n?\s*("+db._IDENT+")",head)[1]
    head=re.sub(r"^(def\s*\n?\s*)"+re.escape(local),lambda m:m[1]+"C."+n,head,1,re.M)
    head=re.sub(r"(def\s+C\.\S+)",r"\1\n  (read : "+E+" → "+K+" → Result "+V+")\n  (write : "+E+" → "+K+" → "+V+" → Result Unit)",head,1)
    body=read.sub("read",body); body=write.sub("write",body)
    for other in table['reaching']:
        for alias in (a for a,ns in aliases.items() if other in ns):
            body=re.sub(r"(?<![\w.'])"+re.escape(alias)+r"(?![\w'])","(C."+other+" read write)",body)
    head=re.sub(r"^/--[\s\S]*?-/\n","",head); head=re.sub(r"^@\[[^\]]*\]\n","",head,flags=re.M)
    return head+':='+body
def order():
    done,out=set(),[]
    def visit(n):
        if n in done: return
        done.add(n)
        for o in sorted(db._refs(db._body(by[n][1]),aliases)&reach):
            if o!=n: visit(o)
        out.append(n)
    for n in sorted(reach): visit(n)
    return out
src='\n\n'.join(copy(n) for n in order())
open(sys.argv[3],'w').write(src)
