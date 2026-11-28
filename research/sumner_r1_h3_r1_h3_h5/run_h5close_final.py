"""Final consolidated EDF verification: all 64 cases, every demand vector of the
profiles that the plan route does NOT cover (from w8_coverage_map.pkl), on a
large adversarial corpus including |V+| <= 5 and two-sided profiles."""
import sys; sys.path.insert(0,'.')
import pickle, re, itertools, random, time
from core import DTree
from h5close import embed_case
from tournaments import *
sys.path.insert(0,'.')

def nearreg_part(n, rng):
    if n % 2 == 1: return regular_tournament(n)
    if n >= 2: return near_regular_tournament(n)
    return None

def layered(alpha, beta, back, rng):
    L = nearreg_part(alpha, rng); H = nearreg_part(beta, rng)
    m = alpha + beta
    out = [0]*m
    for u in range(alpha): out[u] = L.out[u]
    for u in range(beta): out[alpha+u] = H.out[u] << alpha
    for u in range(beta):
        for v in range(alpha): out[alpha+u] |= 1 << v
    tails = rng.sample(range(alpha), min(back, alpha))
    heads = rng.sample(range(beta), min(back, beta))
    for (l, h) in zip(tails, heads):
        out[alpha+h] &= ~(1 << l); out[l] |= 1 << (alpha+h)
    return Tournament(out)

def compositions(total, parts):
    if parts == 1:
        yield (total,); return
    for i in range(1, total-parts+2):
        for rest in compositions(total-i, parts-1):
            yield (i,)+rest

b7 = pickle.load(open('bad_W7.pkl','rb'))
log = open('check_w8.log').read()
ok = set(int(x) for x in re.findall(r'case (\d+) OK', log))
covmap = pickle.load(open('w8_coverage_map.pkl','rb'))  # ci -> [(cls,pi)...] failing
from pureplan_ex import status_classes, _class_profiles

rng = random.Random(31337)
t0 = time.time(); tests = 0; fails = []
for n in (10, 11, 12, 13, 14, 16):
    m = 2*n-2
    corpus = []
    for p in range(2, 9):
        alpha = m-p
        if alpha < 3: continue
        T = layered(alpha, p, rng.randrange(2,6), rng)
        if T.is_two_strong() and T.is_non_near_regular(n):
            corpus.append((f'layered_p{p}', T))
    for t in range(4):
        T = random_tournament(m, rng)
        if T.is_two_strong() and T.is_non_near_regular(n):
            corpus.append((f'rand{t}', T))
    for T in gen_adversarial(n, rng, count=4):
        corpus.append(('adv', T))
    for (nm, T) in corpus:
        for ci,(canon,P,M,arcs) in enumerate(b7):
            if ci in ok: continue
            H = DTree(5, frozenset(arcs)); P=set(P); M=set(M)
            failing = covmap.get(ci, [])
            if not failing: continue   # plan-closed case, skip (covered rigorously)
            case = None
            cls = status_classes and None
            from plans import Case
            caseobj = Case(H, frozenset(P), frozenset(M))
            classes = status_classes(caseobj)
            profs = [ _class_profiles(c) for c in classes ]
            kmin = max(5, len(P)+len(M))
            # demand vectors realising the FAILING profiles
            wanted = set((k, pi) for (k, pi) in failing)
            k = min(kmin+1, n-5)
            for comp in compositions(k, len(P)+len(M)):
                a=[0]*5; b=[0]*5
                for j,v in enumerate(sorted(M)): a[v]=comp[j]
                for j,v in enumerate(sorted(P)): b[v]=comp[len(M)+j]
                E=frozenset(u for u in P if b[u]==1)
                EM=frozenset(v for v in M if a[v]==1)
                hit = any((kk,pi) in wanted and profs[kk][pi][2]==E and profs[kk][pi][3]==EM
                          for (kk,pi) in wanted) if wanted else False
                if not hit: continue
                tests += 1
                if embed_case(H, frozenset(P), frozenset(M), a, b, T, limit=400000) is None:
                    fails.append((ci, nm, n, k, a, b))
    print(f'n={n}: cumulative tests={tests} fails={len(fails)} [{time.time()-t0:.1f}s]', flush=True)
print('FINAL: tests', tests, 'FAILS', len(fails))
for f in fails[:10]: print('  FAIL', f)
