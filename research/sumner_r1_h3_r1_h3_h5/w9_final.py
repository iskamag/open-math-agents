"""Definitive W=9 sweep (per-profile coverage) for cases 1, 3, 11."""
import sys; sys.path.insert(0,'.')
import pickle, time
from multiprocessing import Pool
from core import DTree
from plans import Case
from patterns import gen_patterns
from pureplan_ex import status_classes, feasible_classes, _class_profiles

b7=pickle.load(open('bad_W7.pkl','rb'))
TARGET=(1,3,11)
CASES=[]
for ci in TARGET:
    canon,P,M,arcs=b7[ci]
    case=Case(DTree(5,frozenset(arcs)),frozenset(P),frozenset(M))
    cls=status_classes(case)
    CASES.append((ci,case,cls))
    print(f'case {ci}: {sum(len(_class_profiles(c)) for c in cls)} profiles',flush=True)
PAT9=gen_patterns(9)
print('W=9 patterns:',len(PAT9),flush=True)
CH=20000
def chunks(seq,n):
    for i in range(0,len(seq),n): yield seq[i:i+n]
def work(args):
    ci,case,cls,pchunk=args
    unc_union=set()
    for p in pchunk:
        u,_=feasible_classes(case,p,9,cls)
        if u: unc_union|=set(u)
    return ci,unc_union
if __name__=='__main__':
    t0=time.time()
    jobs=[]
    for (ci,case,cls) in CASES:
        for ch in chunks(PAT9,CH):
            jobs.append((ci,case,cls,ch))
    print('jobs:',len(jobs),flush=True)
    allbad={}
    with Pool(12) as pool:
        for i,(ci,bad) in enumerate(pool.imap_unordered(work,jobs,chunksize=1)):
            allbad.setdefault(ci,set()).update(bad)
            if i%100==0: print(f'  {i}/{len(jobs)} [{time.time()-t0:.1f}s]',flush=True)
    for ci in TARGET:
        print(f'case {ci}: {len(allbad.get(ci,[]))} failing profiles at W=9',flush=True)
    print('done %.1f'%(time.time()-t0))
