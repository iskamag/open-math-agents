"""Exhaustive W=8 pattern check for all 64 residual cases with the CORRECT
joint exhaustion profiles (only profiles realisable by trees with minimum
heart EXACTLY 5)."""
import sys; sys.path.insert(0,'.')
import pickle, re, time
from multiprocessing import Pool
from core import DTree
from plans import Case
from patterns import gen_patterns
from pureplan_ex import find_plan_profile

b7=pickle.load(open('bad_W7.pkl','rb'))
log=open('check_w8.log').read(); ok=set(int(x) for x in re.findall(r'case (\d+) OK',log))
prof=pickle.load(open('profiles_joint.pkl','rb'))
CASES=[]
for i,(canon,P,M,arcs) in enumerate(b7):
    if i in ok: continue
    P,M=set(P),set(M)
    maximal=prof[i][3]   # list of (E, EM) tuples
    CASES.append((i, Case(DTree(5,frozenset(arcs)), frozenset(P), frozenset(M)),
                  [ (frozenset(E), frozenset(EM)) for (E,EM) in maximal ]))
print('cases', len(CASES), 'profiles per case:', [len(c[2]) for c in CASES], flush=True)

PAT8 = gen_patterns(8)

def work(args):
    ci, case, profiles = args
    bad = []
    for pi, p in enumerate(PAT8):
        feas = False
        for (E, EM) in profiles:
            if find_plan_profile(case, p, 8, E, EM) is not None:
                feas = True
                break
        if not feas:
            bad.append(pi)
            if len(bad) >= 5:
                return ci, bad
    return ci, bad

if __name__ == '__main__':
    t0 = time.time()
    results = {}
    with Pool(12) as pool:
        for ci, bad in pool.imap_unordered(work, CASES):
            results[ci] = bad
            status = 'OK  ' if not bad else 'FAIL'
            print(f'{status} case {ci}: {len(bad)} bad patterns '
                  f'(e.g. {bad[:5]}) [{time.time()-t0:.1f}s]', flush=True)
    nfail = sum(1 for v in results.values() if v)
    print('TOTAL cases failing at W=8 (joint profiles):', nfail, '/', len(CASES))
    pickle.dump(results, open('w8_joint_result.pkl','wb'))
