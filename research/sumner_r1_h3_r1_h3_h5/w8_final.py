"""DEFINITIVE width-8 sweep, class-based exact semantics, all 64 residual cases."""
import sys; sys.path.insert(0,'.')
import pickle, re, time
from multiprocessing import Pool
from core import DTree
from plans import Case
from patterns import gen_patterns
from pureplan_ex import status_classes, feasible_classes

b7=pickle.load(open('bad_W7.pkl','rb'))
log=open('check_w8.log').read(); ok=set(int(x) for x in re.findall(r'case (\d+) OK',log))
CASES=[]
for ci,(canon,P,M,arcs) in enumerate(b7):
    if ci in ok: continue
    case=Case(DTree(5,frozenset(arcs)),frozenset(P),frozenset(M))
    CASES.append((ci,case,status_classes(case)))
PAT8=gen_patterns(8)
print('cases',len(CASES),'classes',sum(len(c[2]) for c in CASES),'patterns',len(PAT8),flush=True)

def work(args):
    ci,case,cls=args
    bad=[]
    for p in PAT8:
        unc,_=feasible_classes(case,p,8,cls)
        if unc:
            bad.append(p)
            if len(bad)>=5: return ci,len(cls),bad
    return ci,len(cls),bad

if __name__=='__main__':
    t0=time.time(); hold=[]
    with Pool(12) as pool:
        for ci,ncls,bad in pool.imap_unordered(work,CASES):
            st='OK  ' if not bad else 'HOLD'
            print(f'{st} case {ci} ({ncls} classes): {len(bad)} bad e.g. {bad[:2]} [{time.time()-t0:.1f}s]',flush=True)
            if bad: hold.append(ci)
    print('HOLDOUTS at W=8:',hold,flush=True)
    pickle.dump(hold,open('w8_final_holdouts.pkl','wb'))
