"""Definitive per-profile coverage map at W=8: for each of the 64 cases, the set
of in-scope profiles that fail at least one width-8 pattern (union over patterns
of the per-pattern uncovered profiles)."""
import sys; sys.path.insert(0,'.')
import pickle, re, time
from multiprocessing import Pool
from core import DTree
from plans import Case
from patterns import gen_patterns
from pureplan_ex import status_classes, feasible_classes, _class_profiles

b7=pickle.load(open('bad_W7.pkl','rb'))
log=open('check_w8.log').read(); ok=set(int(x) for x in re.findall(r'case (\d+) OK',log))
CASES=[]
for ci,(canon,P,M,arcs) in enumerate(b7):
    if ci in ok: continue
    case=Case(DTree(5,frozenset(arcs)),frozenset(P),frozenset(M))
    cls=status_classes(case)
    CASES.append((ci,case,cls))
PAT8=gen_patterns(8)
print('cases',len(CASES),flush=True)

def work(args):
    ci,case,cls=args
    unc_union=set()
    for p in PAT8:
        unc,_=feasible_classes(case,p,8,cls)
        if unc:
            unc_union|=set(unc)
    return ci,sorted(unc_union)

if __name__=='__main__':
    t0=time.time(); results={}
    with Pool(11) as pool:
        for ci,unc in pool.imap_unordered(work,CASES):
            results[ci]=unc
            tot_prof=sum(len(_class_profiles(c)) for c in CASES[ci-1][2]) if ci-1<len(CASES) else 0
            print(f'case {ci}: {len(unc)} profiles fail some W=8 pattern [{time.time()-t0:.1f}s]',flush=True)
    pickle.dump(results,open('w8_coverage_map.pkl','wb'))
    ncases_with_holes=sum(1 for v in results.values() if v)
    print('cases with holes:',ncases_with_holes,'/ 64')
