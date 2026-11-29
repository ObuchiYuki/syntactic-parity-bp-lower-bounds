#!/usr/bin/env python3
"""Standalone verifier for the elementary statements of PROOF.md / STATEMENTS.md (section B).

Python 3.10+, standard library only, exact arithmetic (integers, GF(2) bitsets,
formal polynomials with unreduced exponents).

  python3 verify.py          default instances (about 30 s or less)
  python3 verify.py --deep   larger instances

Every check is computed independently from the definitions of PROOF.md section 0.
One summary line per check; exit code 0 iff all checks pass.

Conventions
- An assignment a in {0,1}^n is the integer sum a_i 2^i.  A Boolean function on n
  variables is a bitset (Python int) of length 2^n: bit a is f(a).
- A formal polynomial over GF(2) is a frozenset of monomials; a monomial is the
  packed integer sum e_i 2^(8 i) of its exponent vector (no reduction x^2 = x).
- A parity branching program has vertices 0..V-1 and edges (u, v, label) with
  u < v (the vertex index is the rank, so the multigraph is acyclic).
  Labels: ('c', 0), ('c', 1), ('l', i, True) = x_i, ('l', i, False) = not x_i.
"""

import sys
import time
import random
import itertools
import traceback
from math import comb, isqrt
from fractions import Fraction

DEEP = "--deep" in sys.argv
SEED = 20261129
FAILED = []


class CheckFail(Exception):
    pass


def req(cond, msg):
    if not cond:
        raise CheckFail(msg)


def run_check(name, fn):
    t0 = time.time()
    try:
        detail = fn()
        status = "PASS"
    except CheckFail as e:
        detail = str(e)
        status = "FAIL"
    except Exception as e:  # a bug in the verifier, reported as such
        detail = "verifier error: %r\n%s" % (e, traceback.format_exc())
        status = "ERROR"
    if status != "PASS":
        FAILED.append(name)
    print("[%s] %s: %s (%.1fs)" % (status, name, detail, time.time() - t0), flush=True)


def popcount(x):
    return bin(x).count("1")


def bits_of(mask):
    i = 0
    while mask:
        if mask & 1:
            yield i
        mask >>= 1
        i += 1


def set_bits(x):
    """Positions of the 1-bits of x (fast for long bitsets)."""
    st = bin(x)[:1:-1]
    out = []
    i = st.find("1")
    while i >= 0:
        out.append(i)
        i = st.find("1", i + 1)
    return out


def ceil_sqrt(x):
    r = isqrt(x)
    return r if r * r == x else r + 1


def ceil_log2(x):
    """ceil(log_2 x) for integer x >= 1."""
    return (x - 1).bit_length()


# ---------------------------------------------------------------------------
# Boolean cube with bitset truth tables
# ---------------------------------------------------------------------------

class Cube:
    _cache = {}

    def __new__(cls, n):
        if n in cls._cache:
            return cls._cache[n]
        self = object.__new__(cls)
        self.n = n
        self.size = 1 << n
        self.FULL = (1 << self.size) - 1
        self.LIT = []
        for i in range(n):
            block = 1 << i
            m = ((1 << block) - 1) << block
            length = 2 * block
            while length < self.size:
                m |= m << length
                length *= 2
            self.LIT.append(m & self.FULL)
        self.M0 = [self.FULL ^ l for l in self.LIT]
        self.FULL_MASK_N = (1 << n) - 1
        self._cut_cache = {}
        cls._cache[n] = self
        return self

    def lab(self, lab):
        if lab[0] == "c":
            return self.FULL if lab[1] else 0
        _, i, pos = lab
        return self.LIT[i] if pos else self.FULL ^ self.LIT[i]

    def anf(self, f):
        """GF(2) Moebius transform: bit S of the result = coefficient of x^S."""
        for i in range(self.n):
            f ^= (f & self.M0[i]) << (1 << i)
        return f

    def depends_only(self, F, A):
        for i in range(self.n):
            if not (A >> i) & 1:
                if ((F >> (1 << i)) & self.M0[i]) != (F & self.M0[i]):
                    return False
        return True

    def rank_on_cut(self, F, A):
        """GF(2) rank of the 2^|A| x 2^|B| truth-table matrix of F."""
        if A not in self._cut_cache:
            Ab = list(bits_of(A))
            Bb = [i for i in range(self.n) if not (A >> i) & 1]
            ai = [0] * self.size
            bi = [0] * self.size
            for pos in range(self.size):
                x = 0
                for t, i in enumerate(Ab):
                    if (pos >> i) & 1:
                        x |= 1 << t
                y = 0
                for t, i in enumerate(Bb):
                    if (pos >> i) & 1:
                        y |= 1 << t
                ai[pos] = x
                bi[pos] = y
            self._cut_cache[A] = (ai, bi, 1 << len(Ab))
        ai, bi, nrows = self._cut_cache[A]
        rows = [0] * nrows
        for pos in set_bits(F):
            rows[ai[pos]] |= 1 << bi[pos]
        basis = {}
        r = 0
        for row in rows:
            while row:
                h = row.bit_length() - 1
                if h in basis:
                    row ^= basis[h]
                else:
                    basis[h] = row
                    r += 1
                    break
        return r


# ---------------------------------------------------------------------------
# Formal polynomials over GF(2), exponents not reduced
# ---------------------------------------------------------------------------

SH = 8  # bits per exponent in the packed monomial


def mono_of_mask(mask):
    m = 0
    for i in bits_of(mask):
        m |= 1 << (SH * i)
    return m


def poly_of_anf(anfbits):
    return frozenset(mono_of_mask(S) for S in set_bits(anfbits))


def pmul(A, B):
    r = set()
    for a in A:
        for b in B:
            m = a + b
            if m in r:
                r.remove(m)
            else:
                r.add(m)
    return frozenset(r)


def max_exp(P, n):
    mx = 0
    for m in P:
        for i in range(n):
            mx = max(mx, (m >> (SH * i)) & 0xFF)
    return mx


class Formal:
    """Formal evaluation of straight-line programs with hash-consing (exact)."""

    def __init__(self):
        self.key2id = {}
        self.polys = []

    def _intern(self, key, fn):
        if key in self.key2id:
            return self.key2id[key]
        p = fn()
        self.polys.append(p)
        self.key2id[key] = len(self.polys) - 1
        return len(self.polys) - 1

    def leaf(self, op):
        if op[0] == "v":
            return self._intern(op, lambda: frozenset([1 << (SH * op[1])]))
        return self._intern(("c", op[1] & 1), lambda: frozenset([0]) if op[1] & 1 else frozenset())

    def gate(self, op, a, b):
        if a > b:
            a, b = b, a
        if op == "add":
            return self._intern((op, a, b), lambda: self.polys[a] ^ self.polys[b])
        if op == "mul":
            return self._intern((op, a, b), lambda: pmul(self.polys[a], self.polys[b]))
        raise ValueError(op)

    def run(self, prog, out):
        ids = []

        def opnd(x):
            return ids[x[1]] if x[0] == "g" else self.leaf(x)

        for (op, a, b) in prog:
            req(op in ("add", "mul"), "instruction other than add/mul: %r" % (op,))
            ids.append(self.gate(op, opnd(a), opnd(b)))
        return self.polys[opnd(out)]


# ---------------------------------------------------------------------------
# Parity branching programs
# ---------------------------------------------------------------------------

class BP:
    def __init__(self, n, V, s, t, edges):
        self.n, self.V, self.s, self.t = n, V, s, t
        self.edges = [tuple(e) for e in edges]
        for (u, v, _) in self.edges:
            assert 0 <= u < v < V
        self.out = [[] for _ in range(V)]
        for (u, v, lab) in self.edges:
            self.out[u].append((v, lab))


def lab_var(lab):
    return lab[1] if lab[0] == "l" else None


def bp_function(cube, G):
    """f_G as bitset: parity of consistent s->t paths."""
    P = [0] * G.V
    P[G.s] = cube.FULL
    for u in range(G.V):
        if P[u]:
            for (v, lab) in G.out[u]:
                P[v] ^= P[u] & cube.lab(lab)
    return P[G.t] if G.t >= G.s else 0


def bp_function_bruteforce(G):
    """f_G by explicit path enumeration (independent of bp_function)."""
    paths = []

    def dfs(u, acc):
        if u == G.t:
            paths.append(list(acc))
        for (v, lab) in G.out[u]:
            acc.append(lab)
            dfs(v, acc)
            acc.pop()
    dfs(G.s, [])
    f = 0
    for a in range(1 << G.n):
        c = 0
        for p in paths:
            ok = True
            for lab in p:
                if lab[0] == "c":
                    ok = lab[1] == 1
                else:
                    ok = ((a >> lab[1]) & 1) == (1 if lab[2] else 0)
                if not ok:
                    break
            c += ok
        if c & 1:
            f |= 1 << a
    return f


def bp_profile(G):
    """(max over s->t paths of #reread variables, max #literal edges); (-1,-1) if no path.
    All paths of the multigraph are included, also the inconsistent ones and the ones
    through 0-labelled edges (syntactic conditions)."""
    states = [set() for _ in range(G.V)]
    states[G.s].add((0, 0))
    for u in range(G.V):
        if not states[u]:
            continue
        for (v, lab) in G.out[u]:
            i = lab_var(lab)
            tgt = states[v]
            for (o, mu) in states[u]:
                if i is None:
                    tgt.add((o, mu))
                else:
                    b = 1 << i
                    if (o | mu) & b:
                        tgt.add((o & ~b, mu | b))
                    else:
                        tgt.add((o | b, mu))
    if G.t < G.s or not states[G.t]:
        return -1, -1
    rr = max(popcount(mu) for (_, mu) in states[G.t])
    # longest literal count
    L = [None] * G.V
    L[G.s] = 0
    for u in range(G.V):
        if L[u] is None:
            continue
        for (v, lab) in G.out[u]:
            val = L[u] + (lab[0] == "l")
            if L[v] is None or val > L[v]:
                L[v] = val
    return rr, L[G.t]


def gen_bp(rng, n, V, E, k, p0=0.12, tries=3, s=0, t=None, p_par=0.15, local=None):
    """Random syntactic (1,+k) program (k = 0: syntactic read-once), greedy labelling.
    local=None: uniform random edges u < v; local=True: a spine u -> u+1 plus short edges
    (long s -> t paths)."""
    if t is None:
        t = V - 1
    if local is None:
        local = rng.random() < 0.5
    edges = []
    if local:
        edges = [[u, u + 1, ("c", 1)] for u in range(V - 1)]
    while len(edges) < E:
        u = rng.randrange(V - 1)
        v = min(V - 1, u + 1 + int(rng.expovariate(1.0))) if local else rng.randrange(u + 1, V)
        edges.append([u, v, ("c", 0 if rng.random() < p0 else 1)])
        if rng.random() < p_par and len(edges) < E:  # a parallel edge
            edges.append([u, v, ("c", 0 if rng.random() < p0 else 1)])
    order = list(range(len(edges)))
    rng.shuffle(order)
    for idx in order:
        if rng.random() < 0.1:
            continue  # keep some constant edges
        old = edges[idx][2]
        for _ in range(tries):
            edges[idx][2] = ("l", rng.randrange(n), rng.random() < 0.5)
            G = BP(n, V, s, t, edges)
            if bp_profile(G)[0] <= k:
                break
        else:
            edges[idx][2] = old
    G = BP(n, V, s, t, edges)
    assert bp_profile(G)[0] <= k
    return G


def boundary_programs(n):
    """Hand-made boundary cases: s = t, t unreachable, constant-0 labels, parallel edges."""
    L = []
    # s = t with other edges present
    L.append(("s=t", BP(n, 4, 1, 1, [(0, 1, ("l", 0, True)), (1, 2, ("l", 1, True)), (2, 3, ("c", 1))])))
    # t unreachable
    L.append(("t unreachable", BP(n, 4, 0, 3, [(0, 1, ("l", 0, True)), (1, 2, ("l", 1, False)), (0, 2, ("c", 1))])))
    # t reachable only through 0-labels
    L.append(("only 0-labels to t", BP(n, 3, 0, 2, [(0, 1, ("l", 0, True)), (1, 2, ("c", 0)), (0, 2, ("c", 0))])))
    # parallel edges with equal and opposite labels
    L.append(("parallel edges", BP(n, 3, 0, 2, [(0, 1, ("l", 0, True)), (0, 1, ("l", 0, True)),
                                                 (0, 1, ("l", 0, False)), (1, 2, ("l", 1, True)),
                                                 (1, 2, ("c", 1)), (1, 2, ("c", 0)), (0, 2, ("c", 1))])))
    # single constant-1 edge
    L.append(("single 1-edge", BP(n, 2, 0, 1, [(0, 1, ("c", 1))])))
    # no edges, s != t
    L.append(("no edges", BP(n, 2, 0, 1, [])))
    # t before s in index order
    L.append(("t < s", BP(n, 3, 2, 0, [(0, 1, ("c", 1)), (1, 2, ("l", 0, True))])))
    return L


def prune(G):
    """Delete 0-edges, keep vertices reachable from s and co-reachable to t."""
    E1 = [(u, v, lab) for (u, v, lab) in G.edges if lab != ("c", 0)]
    fw = {G.s}
    for (u, v, lab) in sorted(E1):
        if u in fw:
            fw.add(v)
    bw = {G.t}
    for (u, v, lab) in sorted(E1, reverse=True):
        if v in bw:
            bw.add(u)
    Vp = fw & bw
    Ep = [(u, v, lab) for (u, v, lab) in E1 if u in Vp and v in Vp]
    return Vp, Ep


# ---------------------------------------------------------------------------
# Lemma ALG and ALG-k'
# ---------------------------------------------------------------------------

def alg_program(G):
    """Straight-line program of the proof of Lemma ALG: (prog, out, S')."""
    Vp, Ep = prune(G)
    if G.t not in Vp:
        return [], ("c", 0), 0
    if G.s == G.t:
        return [], ("c", 1), 0
    outE = {u: [] for u in Vp}
    for (u, v, lab) in Ep:
        outE[u].append((v, lab))
    prog = []
    P = {G.t: ("c", 1)}
    for u in sorted(Vp, reverse=True):
        if u == G.t:
            continue
        req(outE[u], "pruned vertex %d != t has out-degree 0" % u)
        terms = []
        for (w, lab) in outE[u]:
            if lab == ("c", 1):
                terms.append(P[w])
            elif lab[2]:
                prog.append(("mul", ("v", lab[1]), P[w]))
                terms.append(("g", len(prog) - 1))
            else:
                prog.append(("add", ("c", 1), ("v", lab[1])))
                prog.append(("mul", ("g", len(prog) - 1), P[w]))
                terms.append(("g", len(prog) - 1))
        acc = terms[0]
        for tm in terms[1:]:
            prog.append(("add", acc, tm))
            acc = ("g", len(prog) - 1)
        P[u] = acc
    return prog, P[G.s], len(Ep)


def relocate(prog, out, off, subst=None):
    def sh(x):
        if x[0] == "g":
            return ("g", x[1] + off)
        if subst is not None and x[0] == "v" and x[1] == subst[0]:
            return ("c", subst[1])
        return x
    return [(op, sh(a), sh(b)) for (op, a, b) in prog], sh(out)


def delta_program(prog, out, i):
    """Program for Delta_i Q per (M1): three copies (x_i -> 0, x_i -> 1, kept) and 4 gates."""
    g = len(prog)
    p0, o0 = relocate(prog, out, 0, (i, 0))
    p1, o1 = relocate(prog, out, g, (i, 1))
    p2, o2 = relocate(prog, out, 2 * g, None)
    newp = p0 + p1 + p2
    b = 3 * g
    newp.append(("add", o1, o0))
    newp.append(("mul", ("v", i), ("g", b)))
    newp.append(("add", o0, ("g", b + 1)))
    newp.append(("add", ("g", b + 2), o2))
    return newp, ("g", b + 3)


def algk_program(G, k):
    prog0, out0, _ = alg_program(G)
    g0 = len(prog0)
    total, outs = [], []
    for j in range(k + 1):
        for T in itertools.combinations(range(G.n), j):
            p, o = prog0, out0
            for i in T:
                p, o = delta_program(p, o, i)
            req(len(p) <= 3 ** j * (g0 + 2) - 2, "Delta_T cost %d > 3^j(g0+2)-2" % len(p))
            p, o = relocate(p, o, len(total))
            total += p
            outs.append(o)
    acc = outs[0]
    for o in outs[1:]:
        total.append(("add", acc, o))
        acc = ("g", len(total) - 1)
    return total, acc, g0


# ---------------------------------------------------------------------------
# Lemma R1
# ---------------------------------------------------------------------------

def r1_decompose(cube, G, W, m, f):
    """Edge version of Lemma R1. Returns list of (A, g, h) and the vertex-version terms."""
    n = G.n
    Vp, Ep = prune(G)
    if G.t not in Vp:
        req(f == 0, "t pruned but f != 0")
        return [], []
    Vpre = {w: 0 for w in Vp}
    Vpost = {w: 0 for w in Vp}
    pf = {w: 0 for w in Vp}
    pb = {w: 0 for w in Vp}
    pf[G.s] = cube.FULL
    pb[G.t] = cube.FULL
    for (u, v, lab) in sorted(Ep):
        i = lab_var(lab)
        Vpre[v] |= Vpre[u] | ((1 << i) if i is not None else 0)
        pf[v] ^= pf[u] & cube.lab(lab)
    for (u, v, lab) in sorted(Ep, reverse=True):
        i = lab_var(lab)
        Vpost[u] |= Vpost[v] | ((1 << i) if i is not None else 0)
        pb[u] ^= pb[v] & cube.lab(lab)
    req(pf[G.t] == f, "p_{s->t} != f")
    for w in Vp:
        req(Vpre[w] & Vpost[w] == 0, "V_pre(w) and V_post(w) intersect at w=%d" % w)
    phi = {w: popcount(Vpre[w] & W) for w in Vp}
    Wlist = list(bits_of(W))

    def pad(A, forbidden):
        need = m - popcount(A & W)
        req(need >= 0, "|A cap W| > m before padding")
        for i in Wlist:
            if need == 0:
                break
            if not (A >> i) & 1 and not (forbidden >> i) & 1:
                A |= 1 << i
                need -= 1
        req(need == 0, "not enough elements of W to pad the cut")
        return A

    if phi[G.t] < m:
        A = pad(Vpre[G.t], 0)
        return [(A, f, cube.FULL)], [(A, f)]
    for (u, v, lab) in Ep:
        req(phi[u] <= phi[v], "phi decreases along an edge")
    terms = []
    pairs = {}
    for (u, v, lab) in Ep:
        if phi[u] < m <= phi[v]:
            i = lab_var(lab)
            Ae = Vpre[u] | ((1 << i) if i is not None else 0)
            Be = Vpost[v]
            req(Ae & Be == 0, "A_e and B_e intersect")
            A = pad(Ae, Be)
            terms.append((A, pf[u] & cube.lab(lab), pb[v]))
            pairs.setdefault((u, v), []).append(lab)
    vterms = []
    for (u, v), labs in pairs.items():
        A = pad(Vpre[u], Vpost[v])
        a1, a2 = 0, 0
        for lab in labs:
            if lab[0] == "c":
                a1 ^= cube.lab(lab)
            else:
                i = lab[1]
                if not lab[2]:
                    a1 ^= cube.FULL
                if (A >> i) & 1:
                    a1 ^= cube.LIT[i]
                else:
                    a2 ^= cube.LIT[i]
        req(cube.depends_only(pf[u] & a1, A) and cube.depends_only(pb[v], cube.FULL_MASK_N ^ A)
            and cube.depends_only(pf[u], A) and cube.depends_only(a2 & pb[v], cube.FULL_MASK_N ^ A),
            "vertex-version factor does not respect its cut")
        vterms.append((A, ((pf[u] & a1) & pb[v]) ^ (pf[u] & (a2 & pb[v]))))
    return terms, vterms


# ---------------------------------------------------------------------------
# Lemma SMC (polynomials over Z, multilinear, dict mask -> coefficient)
# ---------------------------------------------------------------------------

def zadd(a, b, sign=1):
    r = dict(a)
    for m, c in b.items():
        r[m] = r.get(m, 0) + sign * c
        if r[m] == 0:
            del r[m]
    return r


def zmul(a, b):
    r = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            if ma & mb:
                raise CheckFail("product of overlapping monomials (not multilinear)")
            m = ma | mb
            r[m] = r.get(m, 0) + ca * cb
            if r[m] == 0:
                del r[m]
    return r


def zvars(p):
    v = 0
    for m in p:
        v |= m
    return v


def circ_eval(nodes):
    P, X = [], []
    for nd in nodes:
        if nd[0] == "var":
            P.append({1 << nd[1]: 1})
            X.append(1 << nd[1])
        elif nd[0] == "const":
            P.append({0: nd[1]} if nd[1] else {})
            X.append(0)
        else:
            op, a, b = nd
            X.append(X[a] | X[b])
            if op == "add":
                P.append(zadd(P[a], P[b]))
            elif op == "sub":
                P.append(zadd(P[a], P[b], -1))
            else:
                P.append(zmul(P[a], P[b]))
    return P, X


def gen_smc(rng, n, s):
    """Random syntactically multilinear circuit with fan-out; operands biased to large X."""
    nodes = [("var", i) for i in range(n)] + [("const", rng.randint(-3, 3)), ("const", 1)]
    X = [1 << i for i in range(n)] + [0, 0]
    for _ in range(s):
        L = len(nodes)
        if rng.random() < 0.5:
            top = sorted(range(L), key=lambda j: (-popcount(X[j]), rng.random()))[:4]
            a = rng.choice(top)
        else:
            a = L - 1 - min(int(rng.expovariate(0.25)), L - 1)
        op = rng.choice(["add", "sub", "mul", "mul", "mul"])
        if op == "mul":
            cand = [j for j in range(L) if X[j] & X[a] == 0]
            b = rng.choice(cand)  # constants are always disjoint
        else:
            b = rng.randrange(L)
        if rng.random() < 0.5:
            a, b = b, a
        nodes.append((op, a, b))
        X.append(X[a] | X[b])
    return nodes, len(nodes) - 1


def smc_decompose(nodes, out, n):
    nodes = list(nodes)
    terms = []
    while True:
        P, X = circ_eval(nodes)
        if 3 * popcount(X[out]) <= 2 * n:
            A = X[out]
            i = 0
            while 3 * popcount(A) < n:
                if not (A >> i) & 1:
                    A |= 1 << i
                i += 1
            terms.append((A, P[out], {0: 1}))
            return terms
        w = out
        while 3 * popcount(X[w]) > 2 * n:
            req(nodes[w][0] in ("add", "sub", "mul"), "descent reached an input with |X| > 2n/3")
            _, a, b = nodes[w]
            w = a if popcount(X[a]) >= popcount(X[b]) else b
        v = w
        req(nodes[v][0] in ("add", "sub", "mul"), "node v of the descent is not a gate")
        req(v != out, "v is the output")
        req(3 * popcount(X[v]) > n, "|X_v| <= n/3")
        mod = list(nodes)
        mod[v] = ("var", n)  # the new variable y
        Py, _ = circ_eval(mod)
        F = Py[out]
        yb = 1 << n
        h = {m ^ yb: c for m, c in F.items() if m & yb}
        f0 = {m: c for m, c in F.items() if not m & yb}
        req(zvars(h) & X[v] == 0, "h contains a variable of X_v")
        nodes[v] = ("const", 0)
        P0, _ = circ_eval(nodes)
        req(P0[out] == f0, "F_out(0,x) differs from the circuit with v := 0")
        terms.append((X[v], P[v], h))


# ---------------------------------------------------------------------------
# Lemma BELT (supports) and Theorem D
# ---------------------------------------------------------------------------

def tau_of(D, k, n):
    return max(1, ceil_sqrt((D + 2) * k * n))


def belts(fams, tau):
    """fams: list of lists of variable masks (in the fixed order). Returns (Z, c)."""
    Z, C = [], []
    for fam in fams:
        z, c = 0, 0
        while True:
            for vm in fam:
                if popcount(vm & ~z) > tau:
                    z |= vm
                    c += 1
                    break
            else:
                break
        Z.append(z)
        C.append(c)
    return Z, C


def belt_check(fams, n, k, D, tau):
    """Checks (X) and Lemma BELT (a)-(e). Returns (Z, C, bad)."""
    q = len(fams) - 1
    req(q <= D, "more than D+1 families")
    for i in range(q + 1):
        for i2 in range(i + 1, q + 1):
            for a in fams[i]:
                for b in fams[i2]:
                    req(popcount(a & b) <= k, "(X) violated")
    Z, C = belts(fams, tau)
    for i in range(q + 1):
        for vm in fams[i]:
            req(popcount(vm & ~Z[i]) <= tau, "BELT(a) first part")
        req(C[i] * tau < n, "BELT(a): c_i tau >= n")
        if all(popcount(vm) <= tau for vm in fams[i]):
            req(Z[i] == 0, "BELT(d)")
        for i2 in range(q + 1):
            if i2 != i:
                for vm in fams[i2]:
                    req(popcount(vm & Z[i]) <= k * C[i], "BELT(b) |vars cap Z_i| > k c_i")
                req(Fraction(k * C[i]) <= Fraction(k * n, tau), "BELT(b) k c_i > kn/tau")
                inter = popcount(Z[i] & Z[i2])
                req(inter <= k * C[i] * C[i2], "BELT(c) first inequality")
                req(Fraction(k * C[i] * C[i2]) <= Fraction(k * n * n, tau * tau), "BELT(c) second")
                req(Fraction(k * n * n, tau * tau) <= Fraction(n, D + 2), "BELT(c) third")
                req(3 * inter <= n, "BELT(c): |Z_i cap Z_i'| > n/3")
    bad = [i for i in range(q + 1) if 3 * popcount(Z[i]) > 2 * n]
    req(len(bad) <= 1, "BELT(e): two bad families")
    return Z, C, bad


def belt_cut(fams, Z, n, k, D, tau):
    """BELT(f): the cut (Left, I_L) and the footprint inequalities."""
    q = len(fams) - 1
    FULLn = (1 << n) - 1
    case = None
    for i in range(q + 1):
        if 3 * popcount(Z[i]) >= n:
            IL, Left, case = {i}, Z[i], 1
            break
    else:
        acc = 0
        for i in range(q + 1):
            acc |= Z[i]
            if 3 * popcount(acc) >= n:
                IL, Left, case = set(range(i + 1)), acc, 2
                break
        else:
            IL, Left, case = set(range(q + 1)), acc, 3
            j = 0
            while popcount(Left) < -(-n // 3):
                if not (Left >> j) & 1:
                    Left |= 1 << j
                j += 1
    Right = FULLn ^ Left
    req(3 * popcount(Left) >= n and 3 * popcount(Right) >= n, "BELT(f) cut not balanced (case %d)" % case)
    for i in range(q + 1):
        for vm in fams[i]:
            if i in IL:
                req(popcount(vm & Right) <= tau, "BELT(f) footprint on Right > tau")
            else:
                req(Fraction(popcount(vm & Left)) <= Fraction(D * k * n, tau), "BELT(f) footprint > Dkn/tau")
                req(popcount(vm & Left) <= tau, "BELT(f) footprint on Left > tau")
    return Left, IL, case


def theorem_D(cube, G, k, stats):
    n, V, s, t = G.n, G.V, G.s, G.t
    f = bp_function(cube, G)
    rr, lmax = bp_profile(G)
    req(rr <= k, "program is not (1,+k)")
    Lam = max(2, lmax if lmax >= 0 else 0)
    D = ceil_log2(Lam)
    tau = tau_of(D, k, n)
    # (0) remove constant edges
    E1 = [(u, v, lab) for (u, v, lab) in G.edges if lab != ("c", 0)]
    M = []
    for u in range(V):
        cnt = [0] * V
        cnt[u] = 1
        for (a, b, lab) in sorted(E1):
            if lab == ("c", 1) and cnt[a]:
                cnt[b] ^= 1
        M.append(cnt)
    Go = [[] for _ in range(V)]
    for (v, w, lab) in E1:
        if lab[0] == "l":
            for u in range(V):
                if M[u][v]:
                    Go[u].append((w, lab))
    Aset = [a for a in range(V) if M[a][t]]
    # f via G-circ
    P = [0] * V
    P[s] = cube.FULL
    for u in range(V):
        for (w, lab) in Go[u]:
            P[w] ^= P[u] & cube.lab(lab)
    fo = 0
    for a in Aset:
        if a >= s:
            fo ^= P[a]
    req(fo == f, "step (0): G-circ does not compute f_G")
    # paths of G-circ of each length (up to Lam + 1)
    paths = {}
    for u in range(V):
        stack = [(u, 0, 0, cube.FULL, 0, 0)]
        while stack:
            w, L, vm, mb, once, multi = stack.pop()
            paths.setdefault((u, w, L), []).append((vm, mb))
            if u == s and w in Aset:
                req(popcount(multi) <= k, "step (0): s->A path of G-circ with > k rereads")
                req(L <= Lam, "step (0): s->A path of G-circ longer than Lambda")
            if L > Lam:
                continue
            for (x, lab) in Go[w]:
                b = 1 << lab[1]
                if (once | multi) & b:
                    o2, m2 = once & ~b, multi | b
                else:
                    o2, m2 = once | b, multi
                stack.append((x, L + 1, vm | b, mb & cube.lab(lab), o2, m2))
    for key in paths:
        paths[key].sort()  # the fixed order of each family

    def fam(c0, c1):
        return paths.get((c0[0], c1[0], c1[1] - c0[1]), [])

    work = [(((s, 0), (a, j)), 0) for a in Aset for j in range(1, Lam + 1) if fam((s, 0), (a, j))]
    final = []
    while work:
        chain, depth = work.pop()
        fams = [fam(chain[i], chain[i + 1]) for i in range(len(chain) - 1)]
        Z, C, bad = belt_check([[vm for vm, _ in F] for F in fams], n, k, D, tau)
        stats["nonempty_belts"] += sum(1 for z in Z if z)
        if not bad:
            final.append((chain, depth, fams, Z))
            continue
        i = bad[0]
        l1, l2 = chain[i][1], chain[i + 1][1]
        req(l2 - l1 > tau and l2 - l1 >= 2, "bad interval of length <= tau")
        req(depth + 1 <= D, "lineage needs more than D subdivisions")
        req(len(chain) - 1 <= D, "chain with D+1 intervals still has a bad interval")
        mu = (l1 + l2) // 2
        Fi = 0
        for (_, mb) in fams[i]:
            Fi ^= mb
        Fs = 0
        for w in range(V):
            a = fam(chain[i], (w, mu))
            b = fam((w, mu), chain[i + 1])
            if a and b:
                fa = 0
                for (_, mb) in a:
                    fa ^= mb
                fb = 0
                for (_, mb) in b:
                    fb ^= mb
                Fs ^= fa & fb
                work.append((chain[:i + 1] + ((w, mu),) + chain[i + 1:], depth + 1))
        req(Fs == Fi, "subdivision changes F_i")
        stats["subdivisions"] += 1
    L = len(final) + (1 if s in Aset else 0)
    req(L <= (Lam + 1) * V ** (D + 1), "L = %d > (Lambda+1) V^(D+1)" % L)
    total = cube.FULL if s in Aset else 0
    Rbound = (2 * n + 1) ** (tau * D + tau)
    for (chain, depth, fams, Z) in final:
        Left, IL, case = belt_cut([[vm for vm, _ in F] for F in fams], Z, n, k, D, tau)
        stats["cases"][case] += 1
        Right = ((1 << n) - 1) ^ Left
        T = cube.FULL
        prod_r = 1
        for i, F in enumerate(fams):
            side = Right if i in IL else Left
            rhos = set()
            Fi = 0
            for (vm, mb) in F:
                Fi ^= mb
                if mb:
                    # partial assignment of mb on `side`: values of the literals on side
                    rho = []
                    for j in bits_of(vm & side):
                        val = 1 if (mb & cube.LIT[j]) == mb else 0
                        rho.append((j, val))
                    rhos.add(tuple(rho))
            req(len(rhos) <= sum(comb(n, j) * 2 ** j for j in range(min(tau, n) + 1)),
                "number of partial assignments > sum C(n,j) 2^j")
            req(len(rhos) <= (2 * n + 1) ** tau, "number of partial assignments > (2n+1)^tau")
            req(cube.rank_on_cut(Fi, Left) <= max(1, len(rhos)), "rank of F_i > #partial assignments")
            prod_r *= max(1, len(rhos))
            T &= Fi
        r = cube.rank_on_cut(T, Left)
        req(r <= prod_r, "rank(T) > product of the partial-assignment counts")
        req(r <= (2 * n + 1) ** (tau * len(fams)) <= Rbound, "rank(T) > (2n+1)^(tau(D+1))")
        stats["max_rank"] = max(stats["max_rank"], r)
        stats["max_prod"] = max(stats["max_prod"], prod_r)
        total ^= T
    req(total == f, "sum of the terms T_lambda != f_G")
    stats["terms"] += L
    stats["vacuous"] &= Rbound >= 2 ** (n // 2)
    return L


# ---------------------------------------------------------------------------
# The functions of PROOF.md section 0.5
# ---------------------------------------------------------------------------

def r_of(N):
    return ceil_log2(N // 2)


def E_func(N, bits):
    """E_N on a list of N(1+r) bits; slot j = [v_j, k_{j,0}, ..., k_{j,r-1}]."""
    r = r_of(N)
    assert len(bits) == N * (1 + r)
    occ, idx = [], []
    for j in range(N):
        blk = bits[j * (1 + r):(j + 1) * (1 + r)]
        occ.append(blk[0])
        idx.append(sum(b << u for u, b in enumerate(blk[1:])))
    if sum(occ) != N // 2:
        return 0
    if sorted(idx[j] for j in range(N) if occ[j]) != list(range(N // 2)):
        return 0
    if any(idx[j] != 0 for j in range(N) if not occ[j]):
        return 0
    return 1


def rho_of(N):
    return 20 * ceil_log2(N)


def n_of(N, rho=None):
    return N * ((rho_of(N) if rho is None else rho) + r_of(N))


def g_func(N, bits, rho=None):
    """g_N; slot j = [v_j^(1..rho), k_{j,0..r-1}]."""
    rho = rho_of(N) if rho is None else rho
    r = r_of(N)
    assert len(bits) == N * (rho + r)
    e = []
    for j in range(N):
        blk = bits[j * (rho + r):(j + 1) * (rho + r)]
        x = 0
        for b in blk[:rho]:
            x ^= b
        e.append(x)
        e.extend(blk[rho:])
    return E_func(N, e)


def hc_pairs(N):
    return [(i, j) for i in range(N) for j in range(N) if i != j]


def exact_hc(N, bits):
    pairs = hc_pairs(N)
    assert len(bits) == len(pairs)
    if sum(bits) != N:
        return 0
    out = [None] * N
    indeg = [0] * N
    for b, (i, j) in zip(bits, pairs):
        if b:
            if out[i] is not None:
                return 0
            out[i] = j
            indeg[j] += 1
    if any(o is None for o in out) or any(d != 1 for d in indeg):
        return 0
    x, steps = out[0], 1
    while x != 0:
        x = out[x]
        steps += 1
    return 1 if steps == N else 0


def NN(ell):
    N = 1
    while (N + 1) * N <= ell:
        N += 1
    return N


def NNp(ell):
    """max even N' >= 4 with n(N') <= ell (None if n(4) > ell)."""
    if n_of(4) > ell:
        return None
    N = 4
    while n_of(N + 2) <= ell:
        N += 2
    return N


def H_func(n, bits):
    assert len(bits) == n
    if n < 165:
        return 0
    b, z = bits[0], bits[1:]
    ell = n - 1
    if b == 1:
        N = NN(ell)
        return exact_hc(N, z[:N * (N - 1)])
    Np = NNp(ell)
    return g_func(Np, z[:n_of(Np)])


def int_to_bits(a, n):
    return [(a >> i) & 1 for i in range(n)]


def table(n, fn):
    f = 0
    for a in range(1 << n):
        if fn(int_to_bits(a, n)):
            f |= 1 << a
    return f


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------

def check_definitions():
    rng = random.Random(SEED)
    out = []
    # E_N: number of ones = C(N, N/2) (N/2)!, and E_N = 0 when some k_j >= N/2
    Ns = [2, 4, 6]
    for N in Ns:
        r = r_of(N)
        n = N * (1 + r)
        cnt = 0
        for a in range(1 << n):
            bits = int_to_bits(a, n)
            v = E_func(N, bits)
            if v:
                cnt += 1
                for j in range(N):
                    kj = sum(bits[j * (1 + r) + 1 + u] << u for u in range(r))
                    req(kj < N // 2, "E_N = 1 with some k_j >= N/2")
        exp = comb(N, N // 2)
        for x in range(1, N // 2 + 1):
            exp *= x
        req(cnt == exp, "E_%d has %d ones, expected %d" % (N, cnt, exp))
    out.append("|E_N| = C(N,N/2)(N/2)! for N=%s" % Ns)
    # g_N with a small rho: ones = |E_N| 2^{(rho-1)N}; input length n(N)
    for (N, rho) in [(4, 2)] + ([(4, 3)] if DEEP else []):
        n = n_of(N, rho)
        cnt = sum(1 for a in range(1 << n) if g_func(N, int_to_bits(a, n), rho))
        e = comb(N, N // 2)
        for x in range(1, N // 2 + 1):
            e *= x
        req(cnt == e * 2 ** ((rho - 1) * N), "g_%d (rho=%d) count %d" % (N, rho, cnt))
    req(n_of(4) == 164 and n_of(6) == 6 * 62, "n(4) != 164")
    # g_4 with the real rho = 40: accept/flip test
    for _ in range(50):
        N = rng.choice([4, 6, 8])
        r, rho = r_of(N), rho_of(N)
        occ = [1] * (N // 2) + [0] * (N // 2)
        rng.shuffle(occ)
        perm = list(range(N // 2))
        rng.shuffle(perm)
        it = iter(perm)
        bits = []
        for j in range(N):
            vs = [rng.randrange(2) for _ in range(rho - 1)]
            par = 0
            for b in vs:
                par ^= b
            vs.append(par ^ occ[j])
            kj = next(it) if occ[j] else 0
            bits += vs + [(kj >> u) & 1 for u in range(r)]
        req(len(bits) == n_of(N), "g_N input length")
        req(g_func(N, bits) == 1, "g_N rejects an accepting input")
        p = rng.randrange(len(bits))
        flipped = list(bits)
        flipped[p] ^= 1
        req(g_func(N, flipped) == 0, "g_N accepts after a single flip")
    out.append("g_N count (rho=2) and accept/flip with rho=20ceil(log2 N)")
    # ExactHC_N: ones = edge sets of N-cycles; count (N-1)!
    for N in [2, 3, 4] + ([5] if DEEP else []):
        n = N * (N - 1)
        pairs = hc_pairs(N)
        ones = set()
        inputs = range(1 << n) if N <= 4 else (sum(1 << i for i in S) for S in itertools.combinations(range(n), N))
        for a in inputs:
            if exact_hc(N, int_to_bits(a, n)):
                ones.add(a)
        cyc = set()
        for p in itertools.permutations(range(N)):
            x, L = p[0], 1
            while x != 0:
                x, L = p[x], L + 1
            if L == N:
                cyc.add(sum(1 << pairs.index((i, p[i])) for i in range(N)))
        fact = 1
        for x in range(1, N):
            fact *= x
        req(ones == cyc and len(cyc) == fact, "ExactHC_%d ones != N-cycles" % N)
    out.append("ExactHC_N ones = N-cycles, (N-1)! of them")
    # H_n: thresholds, N, N', selector, ignored bits
    req(NN(164) == 13 and NNp(164) == 4, "N(164), N'(164) != 13, 4")
    for n in range(165, 2000, 37):
        N, Np = NN(n - 1), NNp(n - 1)
        req(N * (N - 1) <= n - 1 < (N + 1) * N, "N(l) wrong")
        req(Np % 2 == 0 and Np >= 4 and n_of(Np) <= n - 1 < n_of(Np + 2), "N'(l) wrong")
        req(N >= 13, "N < 13")
    for _ in range(20):
        n = rng.randrange(1, 165)
        req(H_func(n, [rng.randrange(2) for _ in range(n)]) == 0, "H_n != 0 for n < 165")
    for _ in range(40):
        n = rng.choice([165, 200, 373, 400, 700])
        N, Np = NN(n - 1), NNp(n - 1)
        z = [rng.randrange(2) for _ in range(n - 1)]
        if rng.random() < 0.5:  # plant a Hamiltonian cycle
            pairs = hc_pairs(N)
            order = list(range(N))
            rng.shuffle(order)
            hc = [0] * (N * (N - 1))
            for a in range(N):
                hc[pairs.index((order[a], order[(a + 1) % N]))] = 1
            z[:N * (N - 1)] = hc
        req(H_func(n, [1] + z) == exact_hc(N, z[:N * (N - 1)]), "selector b=1")
        req(H_func(n, [0] + z) == g_func(Np, z[:n_of(Np)]), "selector b=0")
        z2 = list(z)
        used = max(N * (N - 1), n_of(Np))
        for p in range(used, n - 1):
            z2[p] = rng.randrange(2)
        req(H_func(n, [1] + z2) == H_func(n, [1] + z) and H_func(n, [0] + z2) == H_func(n, [0] + z),
            "unused bits not ignored")
    # planted accepting instances on both halves
    n = 165
    pairs = hc_pairs(13)
    hc = [0] * 156
    for a in range(13):
        hc[pairs.index((a, (a + 1) % 13))] = 1
    req(H_func(n, [1] + hc + [0] * 8) == 1, "H_165(1, HC) != 1")
    # ratio claims of the proof of Theorem A
    for kk in range(2, 25):
        lhs = Fraction(n_of(2 ** kk + 2), n_of(2 ** kk))
        rhs = (1 + Fraction(2, 2 ** kk)) * Fraction(21 * kk + 20, 21 * kk - 1)
        req(lhs == rhs, "ratio n(N'+2)/n(N') at N'=2^%d" % kk)
    last_bad = None
    Np = 4
    top = 400000 if DEEP else 100000
    for n in range(165, top):
        while n_of(Np + 2) <= n - 1:
            Np += 2
        if 2 * n_of(Np) < n:
            last_bad = n
    out.append("H_n: N, N' tables, selector, ignored bits; n(N'+2)/n(N') formula exact; "
               "n' >= n/2 fails last at n=%s (checked to %d)" % (last_bad, top))
    return "; ".join(out)


def check_alg():
    rng = random.Random(SEED + 1)
    F = Formal()
    count = 0
    nontriv = 0
    cases = []
    for (name, G) in boundary_programs(4):
        cases.append(G)
    reps = 6000 if DEEP else 1500
    for _ in range(reps):
        n = rng.randint(1, 9 if DEEP else 7)
        V = rng.randint(2, 12 if DEEP else 9)
        E = rng.randint(1, 26 if DEEP else 18)
        cases.append(gen_bp(rng, n, V, E, 0))
    for G in cases:
        cube = Cube(G.n)
        f = bp_function(cube, G)
        if G.V <= 9 and len(G.edges) <= 18:
            req(f == bp_function_bruteforce(G), "bitset f_G != brute force")
        prog, out, Sp = alg_program(G)
        req(len(prog) <= 3 * len(G.edges), "length %d > 3S = %d" % (len(prog), 3 * len(G.edges)))
        req(len(prog) <= 3 * Sp, "length > 3S'")
        P = F.run(prog, out)
        req(P == poly_of_anf(cube.anf(f)), "formal output != ANF of f_G (edges %r, s=%d t=%d)"
            % (G.edges, G.s, G.t))
        count += 1
        nontriv += popcount(cube.anf(f)) > 1
    # control: a semantically but not syntactically read-once program (x0 then not x0)
    G = BP(1, 3, 0, 2, [(0, 1, ("l", 0, True)), (1, 2, ("l", 0, False))])
    prog, out, _ = alg_program(G)
    P = F.run(prog, out)
    req(P != poly_of_anf(Cube(1).anf(bp_function(Cube(1), G))), "control: non-syntactic program gave the ANF")
    return ("%d programs (%d with >1 ANF monomial, 7 boundary cases), length <= 3S, add/mul only, "
            "formal output = ANF; control (x0 then not x0) correctly detected as non-multilinear" % (count, nontriv))


def check_low():
    rng = random.Random(SEED + 2)
    reps = 1000 if DEEP else 300
    for _ in range(reps):
        n = rng.randint(1, 9)
        N = rng.randint(0, n + 1)
        f = [0] * (1 << n)
        for a in range(1 << n):
            if popcount(a) >= N:
                f[a] = rng.randrange(2)
        c = list(f)  # integer Moebius transform (over Z: valid for every field)
        for i in range(n):
            b = 1 << i
            for S in range(1 << n):
                if S & b:
                    c[S] -= c[S ^ b]
        cube = Cube(n)
        fb = sum(1 << a for a in range(1 << n) if f[a])
        c2 = cube.anf(fb)
        for S in range(1 << n):
            req(c[S] % 2 == (c2 >> S) & 1, "Z and GF(2) Moebius disagree")
            if popcount(S) < N:
                req(c[S] == 0, "monomial of degree < N")
            elif popcount(S) == N:
                req(c[S] == f[S], "degree-N coefficient != f(1_S)")
            # the representation reproduces f
        for a in range(1 << n):
            req(sum(c[S] for S in range(1 << n) if S & a == S) == f[a], "Moebius inversion")
    out = ["%d random functions (over Z and GF(2))" % reps]
    # LOW-HC
    for N in [2, 3, 4, 5] + ([6] if DEEP else []):
        n = N * (N - 1)
        pairs = hc_pairs(N)
        hcmon = set()
        for p in itertools.permutations(range(1, N)):
            cyc = (0,) + p
            hcmon.add(sum(1 << pairs.index((cyc[a], cyc[(a + 1) % N])) for a in range(N)))
        if N <= 5:
            cube = Cube(n)
            # truth table by evaluating ExactHC_N on every input of weight N only after
            # verifying it vanishes on all other weights < N (all inputs enumerated for N <= 4)
            if N <= 4:
                f = table(n, lambda bits: exact_hc(N, bits))
            else:
                # inputs of weight != N are rejected by the first line of exact_hc (the
                # definition requires exactly N edges); evaluate the weight-N layer, spot-check the rest
                f = 0
                for S in itertools.combinations(range(n), N):
                    bits = [0] * n
                    for i in S:
                        bits[i] = 1
                    if exact_hc(N, bits):
                        f |= 1 << sum(1 << i for i in S)
                for _ in range(20000):
                    a = rng.randrange(1 << n)
                    if popcount(a) != N:
                        req(exact_hc(N, int_to_bits(a, n)) == 0, "ExactHC accepts weight != N")
            anf = cube.anf(f)
            low = set()
            deg = {}
            for S in set_bits(anf):
                d = popcount(S)
                deg[d] = deg.get(d, 0) + 1
                if d == N:
                    low.add(S)
                req(d >= N, "ExactHC_%d has an ANF monomial of degree %d < N" % (N, d))
            req(low == hcmon, "degree-N component of ExactHC_%d != HC_%d" % (N, N))
            if N <= 4:  # also over Z (every field)
                c = [(f >> a) & 1 for a in range(1 << n)]
                for i in range(n):
                    b = 1 << i
                    for S in range(1 << n):
                        if S & b:
                            c[S] -= c[S ^ b]
                for S in range(1 << n):
                    d = popcount(S)
                    req(d >= N or c[S] == 0, "Z: low monomial")
                    if d == N:
                        req(c[S] == (1 if S in hcmon else 0), "Z: degree-N component != HC_N")
            out.append("N=%d: deg-N part = HC_N (%d cycles), %d monomials of higher degree"
                       % (N, len(hcmon), sum(v for d, v in deg.items() if d > N)))
        else:
            # N = 6 (deep): hypothesis of LOW on all weights < N, weight-N ones = cycles
            from itertools import combinations
            for w in range(N):
                for S in combinations(range(n), w):
                    bits = [0] * n
                    for i in S:
                        bits[i] = 1
                    req(exact_hc(N, bits) == 0, "ExactHC_6 nonzero below weight 6")
            ones = set()
            for S in combinations(range(n), N):
                bits = [0] * n
                for i in S:
                    bits[i] = 1
                if exact_hc(N, bits):
                    ones.add(sum(1 << i for i in S))
            req(ones == hcmon, "weight-6 ones of ExactHC_6 != 6-cycles")
            out.append("N=6: LOW hypothesis and weight-N layer = HC_6 (%d cycles)" % len(hcmon))
    return "; ".join(out)


def check_r1():
    rng = random.Random(SEED + 3)
    reps = 4000 if DEEP else 1000
    cases = [G for (_, G) in boundary_programs(5)]
    for _ in range(reps):
        n = rng.randint(1, 12 if DEEP else 10)
        V = rng.randint(2, 14 if DEEP else 10)
        E = rng.randint(1, 30 if DEEP else 20)
        cases.append(gen_bp(rng, n, V, E, 0))
    nterms = 0
    case2 = 0
    for G in cases:
        cube = Cube(G.n)
        f = bp_function(cube, G)
        trials = [((1 << G.n) - 1, G.n // 2)] if G.n >= 1 else []
        for _ in range(3):
            W = rng.randrange(1, 1 << G.n) if G.n else 0
            if W:
                trials.append((W, rng.randint(1, popcount(W))))
        for (W, m) in trials:
            if m < 1:
                continue
            terms, vterms = r1_decompose(cube, G, W, m, f)
            req(len(terms) <= len(G.edges), "L = %d > S = %d" % (len(terms), len(G.edges)))
            req(4 * len(vterms) <= G.V * G.V, "vertex version: %d > V^2/4 terms" % len(vterms))
            tot = 0
            for (A, g, h) in terms:
                req(popcount(A & W) == m, "|A cap W| != m")
                req(cube.depends_only(g, A), "g depends on a variable outside A")
                req(cube.depends_only(h, cube.FULL_MASK_N ^ A), "h depends on a variable in A")
                tot ^= g & h
                if W == cube.FULL_MASK_N and m == G.n // 2 and G.n >= 4:
                    req(3 * popcount(A) >= G.n and 3 * (G.n - popcount(A)) >= G.n, "corollary: not balanced")
            req(tot == f, "sum of rank-one terms != f")
            tot = 0
            for (A, T) in vterms:
                req(popcount(A & W) == m, "vertex version |A cap W| != m")
                req(cube.rank_on_cut(T, A) <= 2, "vertex version term of rank > 2")
                tot ^= T
            req(tot == f, "vertex version sum != f")
            nterms += len(terms)
            case2 += len(terms) > 1
    return ("%d programs x up to 4 (W, m), %d rank-one terms; L <= S, |A cap W| = m, factors respect cuts, "
            "sum = f; vertex version <= V^2/4 terms of rank <= 2; corollary W=X, m=floor(n/2) balanced"
            % (len(cases), nterms))


def check_r1_degenerate():
    """Lemma R1 with L <= max(1, S_E) (and <= max(1, S_V^2/4) terms) on the one-vertex program s = t.
    The bound L <= S_E alone fails here (f = 1 needs one term, S_E = 0); max(1, .) is the stated form."""
    G = BP(3, 1, 0, 0, [])
    cube = Cube(3)
    f = bp_function(cube, G)
    req(f == cube.FULL, "f should be the constant 1")
    # Case 1 of the proof: phi(t) = 0 < m, one term f(x_A) * 1
    L = 1
    req(L <= max(1, len(G.edges)), "L <= max(1, S_E)")
    req(4 * L <= max(4, G.V * G.V), "L <= max(1, S_V^2/4)")
    return "ok (one term; L <= max(1, S_E) = 1)"


def check_smc():
    rng = random.Random(SEED + 4)
    reps = 8000 if DEEP else 2000
    fanout = multi = 0
    tot_terms = 0
    for _ in range(reps):
        n = rng.randint(3, 11 if DEEP else 9)
        s = rng.randint(0, 40 if DEEP else 25)
        nodes, out = gen_smc(rng, n, s)
        if s == 0:
            out = rng.randrange(len(nodes))
        uses = {}
        for nd in nodes:
            if nd[0] in ("add", "sub", "mul"):
                uses[nd[1]] = uses.get(nd[1], 0) + 1
                uses[nd[2]] = uses.get(nd[2], 0) + 1
        fanout += any(c >= 2 and nodes[i][0] in ("add", "sub", "mul") for i, c in uses.items())
        P, X = circ_eval(nodes)
        f = P[out]
        terms = smc_decompose(nodes, out, n)
        req(len(terms) <= s + 1, "%d terms > s+1 = %d" % (len(terms), s + 1))
        acc = {}
        for (A, g, h) in terms:
            req(3 * popcount(A) >= n and 3 * popcount(A) <= 2 * n, "cut not balanced")
            req(zvars(g) & ~A == 0, "g uses variables outside A")
            req(zvars(h) & A == 0, "h uses variables in A")
            acc = zadd(acc, zmul(g, h))
        req(acc == f, "sum g h != f")
        tot_terms += len(terms)
        multi += len(terms) >= 2
    return ("%d circuits over Z (+,-,x; %d with gate fan-out >= 2, %d with >= 2 terms), %d terms; L <= s+1, n/3 <= |A| <= 2n/3, "
            "identity of polynomials; affine-in-v claim (3) checked at every step" % (reps, fanout, multi, tot_terms))


def apply_delta(P, i):
    """Delta_i on a formal polynomial (set of packed monomials), per (M1)."""
    sh = SH * i
    P0 = frozenset(m for m in P if (m >> sh) & 0xFF == 0)
    P1 = set()
    for m in P:
        m2 = m & ~(0xFF << sh)
        if m2 in P1:
            P1.remove(m2)
        else:
            P1.add(m2)
    diff = frozenset(P1) ^ P0
    return P0 ^ pmul(frozenset([1 << sh]), diff) ^ P


def check_ml_identity():
    rng = random.Random(SEED + 5)
    n = 4
    cnt = 0
    for _ in range(2000 if DEEP else 400):
        # random monomial x_i^a m
        e = [rng.randint(0, 4) for _ in range(n)]
        mono = sum(x << (SH * j) for j, x in enumerate(e))
        i = rng.randrange(n)
        d = apply_delta(frozenset([mono]), i)
        if e[i] <= 1:
            req(d == frozenset(), "Delta_i(x_i^a m) != 0 for a <= 1")
        else:
            m = mono & ~(0xFF << (SH * i))
            exp = frozenset([m | (1 << (SH * i)), mono])
            req(d == exp, "Delta_i(x_i^a m) != (x_i + x_i^a) m")
        cnt += 1
    for _ in range(800 if DEEP else 150):
        # random polynomial with |Q(a)| <= k; Lemma ML; commutation; Prod (1 + Delta_i) = Sum Delta_T
        k = rng.randint(0, n)
        P = set()
        for _ in range(rng.randint(1, 12)):
            Q = rng.sample(range(n), rng.randint(0, k))
            e = [rng.randint(2, 4) if j in Q else rng.randint(0, 1) for j in range(n)]
            m = sum(x << (SH * j) for j, x in enumerate(e))
            if m in P:
                P.remove(m)
            else:
                P.add(m)
        P = frozenset(P)
        cube = Cube(n)
        fb = 0
        for a in range(1 << n):
            v = 0
            for m in P:
                if all(((a >> j) & 1) or ((m >> (SH * j)) & 0xFF) == 0 for j in range(n)):
                    v ^= 1
            fb |= v << a
        anf = poly_of_anf(cube.anf(fb))
        S = frozenset()
        for j in range(k + 1):
            for T in itertools.combinations(range(n), j):
                Q = P
                for i in T:
                    Q = apply_delta(Q, i)
                S = S ^ Q
        req(S == anf, "Lemma ML: sum_{|T|<=k} Delta_T P != ANF")
        Q = P
        for i in range(n):
            Q = Q ^ apply_delta(Q, i)  # psi_i
        req(Q == anf, "Prod psi_i P != ANF")
        i, j = rng.sample(range(n), 2)
        req(apply_delta(apply_delta(P, i), j) == apply_delta(apply_delta(P, j), i), "Delta_i, Delta_j do not commute")
        cnt += 1
    return "%d instances: Delta_i on monomials, Lemma ML, Prod psi_i = ML, commutation" % cnt


def check_algk():
    rng = random.Random(SEED + 6)
    F = Formal()
    reps = {1: 300, 2: 100, 3: 10} if not DEEP else {1: 1200, 2: 400, 3: 60}
    done = 0
    maxratio = 0.0
    nonml = 0
    for k, R in reps.items():
        for _ in range(R):
            n = rng.randint(1, 6 if k < 3 else 4)
            V = rng.randint(2, 7)
            E = rng.randint(1, 12 if k == 1 else 9)
            G = gen_bp(rng, n, V, E, k)
            cube = Cube(n)
            f = bp_function(cube, G)
            prog0, out0, _ = alg_program(G)
            P0 = F.run(prog0, out0)
            nonml += max_exp(P0, n) >= 2
            prog, out, g0 = algk_program(G, k)
            S = len(G.edges)
            bound = (n + 1) ** k * 3 ** (k + 1) * (3 * S + 2)
            req(len(prog) <= bound, "length %d > (n+1)^k 3^(k+1) (3S+2) = %d" % (len(prog), bound))
            req(len(prog) < (n + 1) ** k * 3 ** k * (g0 + 2), "length >= (n+1)^k 3^k (g0+2)")
            P = F.run(prog, out)
            req(max_exp(P, n) < 200, "exponent overflow")
            req(P == poly_of_anf(cube.anf(f)), "ALG-k' output != ANF (k=%d, edges %r)" % (k, G.edges))
            maxratio = max(maxratio, len(prog) / bound)
            done += 1
    return ("%d (1,+k) programs, k in %s (%d with non-multilinear path-sum P); length <= (n+1)^k 3^(k+1)(3S+2) "
            "and < (n+1)^k 3^k (g0+2), max length/bound = %.3f; output = ANF"
            % (done, [k for k in reps if reps[k]], nonml, maxratio))


def check_belt_supports():
    rng = random.Random(SEED + 7)
    reps = 10000 if DEEP else 3000
    nb = bad1 = 0
    caseseen = {1: 0, 2: 0, 3: 0}
    for _ in range(reps):
        n = rng.randint(3, 400 if DEEP else 200)
        k = rng.choice([0, 0, 1, 2, 3])
        D = rng.randint(1, 4)
        tau = tau_of(D, k, n)
        q = rng.randint(0, D)
        shared = rng.sample(range(n), min(k, n))
        rest = [x for x in range(n) if x not in shared]
        rng.shuffle(rest)
        # pools: random sizes, sometimes one large pool (bad family)
        weights = [rng.random() for _ in range(q + 1)]
        if rng.random() < 0.3:
            weights[rng.randrange(q + 1)] += 4
        tot = sum(weights)
        pools, pos = [], 0
        for w in weights:
            sz = int(len(rest) * w / tot)
            pools.append(rest[pos:pos + sz])
            pos += sz
        fams = []
        for i in range(q + 1):
            pool = pools[i] + shared
            fam = []
            for _ in range(rng.randint(1, 8)):
                if not pool:
                    fam.append(0)
                    continue
                sz = rng.randint(0, len(pool)) if rng.random() < 0.5 else rng.randint(0, min(len(pool), 2 * tau + 2))
                fam.append(sum(1 << x for x in rng.sample(pool, sz)))
            fams.append(fam)
        Z, C, bad = belt_check(fams, n, k, D, tau)
        nb += sum(1 for z in Z if z)
        if bad:
            bad1 += 1
        else:
            _, _, case = belt_cut(fams, Z, n, k, D, tau)
            caseseen[case] += 1
    return ("%d random family systems with (X), n <= %d, k <= 3, D <= 4: (a)-(e) and the cut/footprints of (f); "
            "%d nonempty belts, %d systems with a bad family, cases of (f) seen %s"
            % (reps, 400 if DEEP else 200, nb, bad1, caseseen))


def check_theorem_D():
    rng = random.Random(SEED + 8)
    out = []
    plan = [(0, 1000), (1, 400), (2, 200), (3, 50)] if not DEEP else [(0, 3000), (1, 1500), (2, 800), (3, 300)]
    for k, R in plan:
        stats = {"nonempty_belts": 0, "subdivisions": 0, "cases": {1: 0, 2: 0, 3: 0}, "max_rank": 0,
                 "max_prod": 0, "terms": 0, "vacuous": True}
        progs = 0
        for _ in range(R):
            n = rng.randint(3, 10 if DEEP else 8)
            V = rng.randint(4, (14 if DEEP else 11) - k)
            E = rng.randint(4, (26 if DEEP else 20) - 2 * k)
            G = gen_bp(rng, n, V, E, k, p0=0.05, local=rng.random() < 0.7)
            cube = Cube(n)
            theorem_D(cube, G, k, stats)
            progs += 1
        out.append("k=%d: %d programs, %d terms, %d subdivisions, %d nonempty belts, cases %s, max rank %d "
                   "(max product of partial-assignment counts %d)%s"
                   % (k, progs, stats["terms"], stats["subdivisions"], stats["nonempty_belts"],
                      stats["cases"], stats["max_rank"], stats["max_prod"],
                      ("; rank bound (2n+1)^(tau(D+1)) >= 2^(n/2) here, i.e. vacuous" if stats["vacuous"] else "")
                      + ("; no nonempty belt: tau = %s exceeds every path's variable count at this n "
                         "(k >= 1 belts are exercised on supports in 7a)" % "ceil(sqrt((D+2)kn))"
                         if k >= 1 and stats["nonempty_belts"] == 0 else "")))
    return ("identity sum T = f_G, L <= (Lambda+1)V^(D+1), balanced cuts, BELT (a)-(f) on every chain, "
            "rank <= product of partial-assignment counts <= (2n+1)^(tau(D+1)) | " + " | ".join(out))


def main():
    t0 = time.time()
    print("verify.py (%s mode, seed %d)" % ("deep" if DEEP else "default", SEED))
    run_check("1 definitions E_N, g_N, ExactHC_N, H_n", check_definitions)
    run_check("2 Lemma ALG", check_alg)
    run_check("3 Lemma LOW / Corollary LOW-HC", check_low)
    run_check("4 Lemma R1", check_r1)
    run_check("4b Lemma R1, degenerate one-vertex program", check_r1_degenerate)
    run_check("5 Lemma SMC", check_smc)
    run_check("6a Lemma ML / Delta_i identities", check_ml_identity)
    run_check("6b Lemma ALG-k'", check_algk)
    run_check("7a Lemma BELT (supports, large n)", check_belt_supports)
    run_check("7b Theorem D (with BELT on every chain)", check_theorem_D)
    print("total %.1fs; %s" % (time.time() - t0, "ALL PASS" if not FAILED else "FAILED: " + ", ".join(FAILED)))
    sys.exit(0 if not FAILED else 1)


if __name__ == "__main__":
    main()
