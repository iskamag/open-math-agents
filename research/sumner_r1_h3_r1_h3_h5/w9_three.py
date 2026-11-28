"""Full W=9 pattern sweep for the three holdout cases (1, 3, 11)."""
import sys; sys.path.insert(0,'.')
import pickle, re, time
from multiprocessing import Pool
from core import DTree
from plans import Case
from patterns import gen_patterns
from pureplan_ex import find_plan_profile

b7=pickle.load(open('bad_W7.pkl','rb'))
prof=pickle.load(open('profiles_joint.pkl','rb'))
TARGET=(1,3,11)
CASES=[]
for ci in TARGET:
    canon,P,M,arcs=b7[ci]
    maximal=prof[ci][3]
    CASES.append((ci, Case(DTree(5,frozenset(arcs)),frozenset(P),frozenset(M)),
                 [ (frozenset(E),frozenset(EM)) for (E,EM) in maximal ]))
    print('case',ci,'P',sorted(P),'M',sorted(M),'profiles',maxal if (maxal:=maximal) else maximal,flush=True)

# split patterns into chunks for the pool
CHUNK=20000
def chunks(seq,n):
    for i in range(0,len(seq),n): yield seq[i:i+n]

pats9=gen_patterns(9)
print('W=9 patterns:',len(pats9),flush=True)

def work(args):
    ci, case, profiles, pchunk = args
    bad=[]
    for p in pchunk:
        feas=False
        for (E,EM) in profiles:
            if find_plan_profile(case,p,9,E,EM) is not None:
                feas=True; break
        if not feas: bad.append(p)
    return ci, bad

if __name__=='__main__':
    t0=time.time()
    jobs=[]
    for (ci,case,profiles) in CASES:
        for ch in chunks(pats9,CHUNK):
            jobs.append((ci,case,profiles,ch))
    print('jobs:',len(jobs),flush=True)
    allbad={}
    with Pool(12) as pool:
        for i,(ci,bad) in enumerate(pool.imap_unordered(work,jobs,chunksize=1)):
            allbad.setdefault(ci,[]).extend(bad)
            if i%50==0:
                print(f'  {i}/{len(jobs)} done [{time.time()-t0:.1f}s]',flush=True)
    for ci in TARGET:
        print(f'case {ci}: {len(allbad.get(ci,[]))} bad patterns', allbad.get(ci,[])[:10],flush=True)
    print('TOTAL bad:',sum(len(v) for v in allbad.values()),'time %.1f'%(time.time()-t0))
