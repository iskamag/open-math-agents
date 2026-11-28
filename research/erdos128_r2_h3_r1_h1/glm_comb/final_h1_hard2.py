"""Hard-constrained SA starting from the H1-feasible Andrasfai graph A5."""
import numpy as np
from core import andrasfai, color3, alpha_exact, d2_exact
from search import repair_tf, eval_weighted

def sa_hard(m, steps, seed, objective, init):
    rng = np.random.default_rng(seed)
    A, w, part = init[0].astype(int), init[1].copy(), init[2].copy()
    def feasible(A, w, part):
        C = [part == c for c in range(3)]
        Wc = [float(w[C[c]].sum()) for c in range(3)]
        if min(Wc) <= 0.2: return False
        eAB = float((w*C[0]) @ (A @ (w*C[1]))); eAC = float((w*C[0]) @ (A @ (w*C[2])))
        eBC = float((w*C[1]) @ (A @ (w*C[2])))
        if min(eAB, eAC, eBC) <= 0.03: return False
        if 0.5*float(w @ (A @ w)) <= 0.12: return False
        if alpha_exact(A, w) >= 0.4: return False
        if m <= 14 and d2_exact(A, w) <= 121/4050: return False
        return True
    assert feasible(A, w, part), "init infeasible"
    def val(A, w, part):
        d = eval_weighted(A, w, part, exact=True, rng=rng)
        return (min(d["F1"], d["Xu"]) if objective == "families" else d["mh"]), d
    v, d = val(A, w, part)
    best = (v, d)
    for step in range(steps):
        T = 0.003 * (1e-5/0.003) ** (step/steps)
        r = rng.random()
        if r < 0.35:
            cand = [(i, j) for i in range(m) for j in range(i+1, m) if part[i] != part[j]]
            if not cand: continue
            i, j = cand[rng.integers(len(cand))]
            A2 = A.copy(); A2[i, j] = A2[j, i] = 1 - A2[i, j]
            A2 = repair_tf(A2, part, rng); w2 = w; p2 = part
        else:
            A2 = A; p2 = part
            w2 = np.maximum(0, w + rng.normal(scale=0.02, size=m))
            if w2.sum() <= 0: continue
            w2 = np.maximum(w2, 0.01); w2 /= w2.sum()
        if not feasible(A2, w2, p2): continue
        v2, d2 = val(A2, w2, p2)
        if v2 >= v or rng.random() < np.exp((v2-v)/max(T, 1e-12)):
            A, w, part, v, d = A2, w2, p2, v2, d2
            if v > best[0]: best = (v, d)
    return best

if __name__ == "__main__":
    G = andrasfai(5); n = G.shape[0]; col = np.array(color3(G))
    init = (G, np.ones(n)/n, col)
    print("A5 H1-feasible; mh =", round(eval_weighted(G.astype(float), np.ones(n)/n, col, exact=True)["mh"],6))
    for obj in ["families", "exact"]:
        bv = -1; bd = None
        for sd in range(3):
            v, d = sa_hard(n, 1200, sd*313+ord(obj[0]), obj, init)
            if v > bv: bv, bd = v, d
        print(f"obj={obj}: max over H1-feasible = {bv:.6f}  (E0=0.020000)")
        print(f"   alpha={bd['alpha']:.4f} Wc={np.round(bd['Wc'],3)} e={bd['e']:.4f} "
              f"D2={bd['D2']:.4f} F1={bd['F1']:.6f} Xu={bd['Xu']:.6f} mh={bd['mh']:.6f}")
