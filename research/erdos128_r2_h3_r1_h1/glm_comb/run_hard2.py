import sys
import numpy as np
sys.path.insert(0, "/home/iskam/src/vibe/maths/e128_h3_tri")
from opt_3col import sa_search
import search
from core import min_half_exact
from scipy.optimize import linprog
from test_claimC import bipartite

def weighted_psi(A, w):
    from itertools import combinations
    m = A.shape[0]; best = np.inf; arg=None
    for mask in range(1, 1 << m):
        S = [i for i in range(m) if (mask >> i) & 1]
        if not all(not A[i,j] for i,j in combinations(S,2)): continue
        comp = [i for i in range(m) if i not in S]
        if not bipartite(A, comp): continue
        a = float(w[S].sum()); q = 0.5 - a
        if q < -1e-12: continue
        if q < 1e-12: best=0.0; arg=(S,None); continue
        if float(w[comp].sum()) < q - 1e-12: continue
        dS = A[np.ix_(comp,S)] @ w[S] if S else np.zeros(len(comp))
        mm=len(comp); A_ub=[]; b_ub=[]
        for ii in range(mm):
            for jj in range(ii+1,mm):
                if A[comp[ii],comp[jj]]:
                    row=np.zeros(mm); row[ii]=1; row[jj]=1; A_ub.append(row); b_ub.append(1.0)
        res = linprog(dS, A_ub=np.array(A_ub) if A_ub else None, b_ub=np.array(b_ub) if b_ub else None,
                      A_eq=w[comp].reshape(1,-1), b_eq=np.array([q]), bounds=[(0,1)]*mm, method="highs")
        if res.success and res.fun < best: best=float(res.fun); arg=(S,res.x)
    return best, arg

res = []
for (na,nb,nc) in [(4,4,4),(5,4,3),(5,5,5),(4,3,3)]:
    for seed in range(3):
        v, al, ed, cs, bA, bw = sa_search(na,nb,nc, alpha_cap=None, steps=1200, seed=seed)
        res.append((v, al, (na,nb,nc), seed, bA, bw))
for (na,nb,nc) in [(4,4,4),(5,4,3),(5,5,5)]:
    for seed in range(3):
        v, al, ed, cs, bA, bw = sa_search(na,nb,nc, alpha_cap=0.39, steps=1500, seed=100+seed)
        res.append((v, al, (na,nb,nc), 100+seed, bA, bw))
res.sort(key=lambda t:-t[0])
for v, al, sz, seed, A, w in res[:10]:
    part = np.array([0]*sz[0]+[1]*sz[1]+[2]*sz[2])
    d = search.eval_weighted(A, w, part, exact=True)
    ps, arg = weighted_psi(A, w)
    print(f"sz={sz} seed={seed} minhalf={d['mh']:.6f} alpha={d['alpha']:.4f} e={d['e']:.4f} "
          f"F1={d['F1']:.6f} Xu={d['Xu']:.6f} Psi={ps:.6f}")
    print("   A=", A.astype(int).tolist())
    print("   part=", part.tolist(), " w=", np.round(w,4).tolist())
