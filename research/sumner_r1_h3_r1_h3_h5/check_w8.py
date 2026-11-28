import pickle, time, os, sys
from multiprocessing import Pool
from plans import Case
from core import DTree
from patterns import gen_patterns
import pureplan

bad7 = pickle.load(open('bad_W7.pkl','rb'))
CASES = [Case(DTree(5, frozenset(arcs)), frozenset(P), frozenset(M)) for (canon,P,M,arcs) in bad7]
PAT8 = gen_patterns(8)

def work(args):
    ci, c = args
    bad = []
    for pi, p in enumerate(PAT8):
        if not pureplan.feasible(c, p, 8):
            bad.append(pi)
    return ci, len(bad), bad[:5]

if __name__ == '__main__':
    print('cases', len(CASES), 'patterns', len(PAT8), flush=True)
    t0 = time.time()
    with Pool(12) as pool:
        for ci, nbad, ex in pool.imap_unordered(work, list(enumerate(CASES))):
            if nbad:
                print(f'case {ci} core {sorted(CASES[ci].H.arcs)} P{sorted(CASES[ci].P)} M{sorted(CASES[ci].M)} fails {nbad}/{len(PAT8)} e.g. {ex}', flush=True)
            else:
                print(f'case {ci} OK', flush=True)
    print('done %.1fs' % (time.time()-t0), flush=True)
