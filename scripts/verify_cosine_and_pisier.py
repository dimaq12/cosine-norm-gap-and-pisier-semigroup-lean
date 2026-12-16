#!/usr/bin/env python3
"""
Deterministic numerical verification stand for:
  Part I  -- Cosine functions and Chebyshev sequences (zero-3/2 and zero-2 laws).
  Part II -- B-convexity, the Walsh-Poisson noise semigroup in real and complex time,
             rotational complexification, and Pisier's theorem (B-convexity <-> K-convexity).

Sections evaluated:
  [1] Exact algebra: Chebyshev polynomials of matrices, d'Alembert's equation, commutation,
      doubling and tripling identities, quadratic growth on unipotent perturbations;
  [2] Cosine sequences T_n(T): the quantitative dyadic law, the zero-3/2 threshold and its
      attainment at -1/2 and on order-3 idempotent perturbations;
  [3] Cosine functions C(t) = sum t^(2n) A^n / (2n)!: dyadic decay rate 4^(-k), generator
      recovery, square-root contraction for the zero-2 law, diagonal sharpness examples;
  [4] Exact Walsh calculus on Omega_m = {-1, 1}^m: P_z, number operator, resolvent R(lambda),
      half-plane identity around 1 + P_{t_0}, discrete root-of-unity isolation of Rad_1;
  [5] Sign averages, rotational complexification on X x X, and products prod (1 - P_j) for
      commuting contractive projections;
  [6] Defect ||(1 - P_t)^N|| on L^2(Omega_m; l_1^(2^m)) (exact radial total variation) and on
      L^2(Omega_m; l_p^n) for 1 < p <= 2, plus resolvent and imaginary-time behaviour;
  [7] First-order Walsh projection ||Rad_1|| on L^2(Omega_m; l_1^(2^m)) (exact rational E|S_m|)
      compared with fixed-dimension l_1^d and uniformly convex l_p^n (1 < p <= 2).

Methodological conventions for L^2(Omega_m; X):
  (a) Convolution T with kernel k on Omega_m satisfies ||T|| <= sum |k| for every X, with
      equality when X = l_1^(2^m) (attained on f(e) = basis vector e_e).
  (b) Complex interpolation between l_1 and l_2 gives ||T|| <= (sum |k|)^h (max |k_hat|)^(1-h)
      on L^2(Omega_m; l_p^n) for 1 <= p <= 2, h = 2/p - 1, hence ||(1 - P_t)^N|| <= 2^(N h).
  (c) Duality and Khinchin's inequality give ||Rad_1|| <= 1 / sqrt(p - 1) on L^2(Omega_m; l_p^n)
      for 1 < p <= 2, uniformly in m and n.
  (d) Nonlinear power iteration over test functions and grid searches over t yield lower
      estimates of suprema; exact rational values are recorded separately.

Output: `cosine_and_pisier_verification.json` next to this script.
Exit code is 0 iff all 90 correctness checks pass.
"""

import json
import math
import os
import sys
import time
from fractions import Fraction as Fr
from itertools import product

for _name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_name] = "1"

import numpy as np
import scipy
import scipy.linalg as sla
from scipy.special import gammaln

T_START = time.perf_counter()
SEED = 20261215
rng = np.random.default_rng(SEED)
checks, one_sided, meas, timings = {}, {}, {}, {}


def say(*a):
    print(*a, flush=True)


def check(name, value):
    if name in checks:
        raise RuntimeError("repeated check name " + name)
    checks[name] = bool(value)


_last = [T_START]


def section_done(name):
    now = time.perf_counter()
    timings[name] = now - _last[0]
    _last[0] = now
    say(f"-- {name}: {timings[name]:.1f}s")


# ---------------------------------------------------------------------------
# Exact matrices (object arrays of int or Fraction) and norms
# ---------------------------------------------------------------------------
def ident(n):
    return np.array([[int(i == j) for j in range(n)] for i in range(n)], dtype=object)


def int_matrix(n, bound):
    return np.array(rng.integers(-bound, bound + 1, (n, n)).tolist(), dtype=object)


def rat_matrix(n, bound, den):
    a = rng.integers(-bound, bound + 1, (n, n))
    return np.array([[Fr(int(x), den) for x in row] for row in a], dtype=object)


def same(X, Y):
    return bool(np.all(X == Y))


def row_norm(X):                                  # operator norm on l_infinity^n, exact
    return max(sum(abs(x) for x in row) for row in X)


def col_norm(X):                                  # operator norm on l_1^n, exact
    return row_norm(X.T)


def cheb_list(T, nmax):
    """T_0(T), ..., T_nmax(T) from the three-term recursion."""
    out = [ident(T.shape[0]) if T.dtype == object else np.eye(T.shape[0], dtype=T.dtype), T]
    for _ in range(nmax - 1):
        out.append(2 * T.dot(out[-1]) - out[-2])
    return out


def op_norms(X):
    """Norms of a matrix on l_1^n, l_2^n, l_infinity^n."""
    a = np.abs(X)
    return {"l1": float(a.sum(0).max()), "l2": float(np.linalg.norm(X, 2)), "linf": float(a.sum(1).max())}


NORMS = ("l1", "l2", "linf")

# ---------------------------------------------------------------------------
# [1] Exact algebra
# ---------------------------------------------------------------------------
say("[1] exact algebra")


def padd(p, q, c=1):
    n = max(len(p), len(q))
    r = [(p[i] if i < len(p) else 0) + c * (q[i] if i < len(q) else 0) for i in range(n)]
    while len(r) > 1 and r[-1] == 0:
        r.pop()
    return r


def pmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def pcomp(p, q):
    r = [0]
    for a in reversed(p):
        r = padd(pmul(r, q), [a])
    return r


TP = [[1], [0, 1]]
for _n in range(2, 101):
    TP.append(padd(pmul([0, 2], TP[-1]), TP[-2], -1))
check("chebyshev_composition_T_m_T_n_exact",
      all(pcomp(TP[m], TP[n]) == TP[m * n] for m in range(11) for n in range(11)))
check("chebyshev_product_formula_exact",
      all(pmul([2], pmul(TP[m], TP[n])) == padd(TP[m + n], TP[abs(m - n)])
          for m in range(1, 31) for n in range(1, 31)))
check("chebyshev_value_one_and_derivative_n_squared_exact",
      all(sum(TP[n]) == 1 and sum(i * a for i, a in enumerate(TP[n])) == n * n for n in range(101)))

ok_dal = ok_com = ok_id = True
sets = 0
for n in (1, 2, 3, 4, 6):
    for trial in range(8):
        T = int_matrix(n, 4) if trial % 2 == 0 else rat_matrix(n, 6, int(rng.integers(2, 6)))
        C, one = cheb_list(T, 16), ident(n)
        sets += 1
        ok_dal &= all(same(C[a + b] + C[a - b], 2 * C[a].dot(C[b])) for a in range(9) for b in range(a + 1))
        ok_com &= all(same(C[a].dot(C[b]), C[b].dot(C[a])) for a in range(1, 9) for b in range(1, a))
        for s in (1, 2, 5):
            c, c2, c3 = C[s], C[2 * s], C[3 * s]
            E, D = one - c, c - one
            E2 = E.dot(E)
            F, G = 3 * one - 2 * E, 2 * c + one
            ok_id &= same(one - c2, 2 * E.dot(one + c)) and same(one - c2, 4 * E - 2 * E2)
            ok_id &= same(c2 - one, 2 * D.dot(D) + 4 * D) and same(c2 - c, G.dot(D))
            ok_id &= same(one - c3, E.dot(F).dot(F)) and same(one - c3, 9 * E - 12 * E2 + 4 * E2.dot(E))
            ok_id &= same(c3 - one, D.dot(G).dot(G))
check("dalembert_equation_for_chebyshev_sequences_exact", ok_dal)
check("values_of_cosine_sequence_commute_exact", ok_com)
check("doubling_and_tripling_identities_exact", ok_id)
meas["algebra"] = {"matrices_tested": sets, "identity_triples_tested": 3 * sets}

# T_n(1+M) = 1 + n^2 M for M^2 = 0;  1 + n^2 M + n^2 (n^2-1)/6 M^2 for M^3 = 0
ok_nil = True
for n in (2, 3, 4, 5):
    for _ in range(6):
        S = np.array(np.triu(rng.integers(-3, 4, (n, n)), 1) + np.eye(n, dtype=int)).astype(object)
        Si, M0 = ident(n), ident(n) - S            # S unipotent: S^{-1} = sum (1-S)^k
        P_ = ident(n)
        for _k in range(n):
            P_ = P_.dot(M0); Si = Si + P_
        J = np.zeros((n, n), dtype=object); J[0, n - 1] = int(rng.integers(1, 5))
        M = S.dot(J).dot(Si)
        C = cheb_list(ident(n) + M, 40)
        ok_nil &= same(M.dot(M), 0 * M) and all(same(C[k], ident(n) + k * k * M) for k in range(41))
        if n >= 3:
            J = np.zeros((n, n), dtype=object); J[0, 1] = 2; J[1, n - 1] = 3
            M = S.dot(J).dot(Si)
            C = cheb_list(ident(n) + M, 40)
            ok_nil &= all(same(C[k], ident(n) + k * k * M + (k * k * (k * k - 1) // 6) * M.dot(M))
                          for k in range(41))
check("unipotent_matrices_quadratic_growth_exact", ok_nil)
section_done("exact_algebra")

# ---------------------------------------------------------------------------
# [2] Cosine sequences: zero-3/2 law
# ---------------------------------------------------------------------------
say("[2] cosine sequences")
half = Fr(-1, 2)
v = [Fr(1), half]
for _ in range(3000):
    v.append(2 * half * v[-1] - v[-2])
check("values_at_minus_half_exact", all(v[n] == (1 if n % 3 == 0 else half) for n in range(3001)))
check("sup_at_minus_half_equals_three_halves_exact", max(abs(1 - x) for x in v[1:]) == Fr(3, 2))

# non-scalar examples: T = 1 - (3/2) Q with Q idempotent; T_n(T) = T or 1; sup = (3/2) ||Q||
ok_q, qn = True, []
for c in (Fr(0), Fr(1, 3), Fr(1, 2), Fr(1), Fr(5, 2)):
    Q = np.array([[Fr(1), c], [Fr(0), Fr(0)]], dtype=object)
    T = ident(2) - Fr(3, 2) * Q
    C = cheb_list(T, 60)
    sup = max(row_norm(ident(2) - X) for X in C[1:])
    ok_q &= sup == Fr(3, 2) * row_norm(Q) and all(same(C[n], ident(2) if n % 3 == 0 else T) for n in range(61))
    qn.append([float(row_norm(Q)), float(sup)])
check("idempotent_perturbations_of_order_three_exact", ok_q)

# doubling inequality 2 (2 - ||E||) ||E|| <= ||1 - (2 x^2 - 1)||, exact in two algebra norms
ok_d, cnt, best = True, 0, Fr(0)
for trial in range(3000):
    n = int(rng.integers(1, 5))
    den = int(rng.integers(1, 9))
    x = rat_matrix(n, int(rng.integers(1, 5)), den)
    if trial % 3 == 0:                             # close to 1
        x = ident(n) + x * Fr(1, int(rng.integers(3, 40)))
    if trial % 3 == 1:                             # close to -1/2
        x = Fr(-1, 2) * ident(n) + x * Fr(1, int(rng.integers(10, 400)))
    y = 2 * x.dot(x) - ident(n)
    for nm in (row_norm, col_norm):
        e, e2 = nm(ident(n) - x), nm(ident(n) - y)
        lhs = 2 * (2 - e) * e
        ok_d &= lhs <= e2
        cnt += 1
        if n > 1 and e2 > 0:
            best = max(best, Fr(lhs) / e2)
check("doubling_inequality_exact", ok_d)
meas["doubling_inequality"] = {"pairs": cnt, "largest_ratio_lhs_to_rhs_for_size_at_least_2": float(best)}

# dyadic law: whenever all ||1 - T_{2^k}(T)|| <= q < 3/2 for k < K, ||1-T|| <= (2(2-q))^{-K} ||1 - T_{2^K}||
ok_law, reach_min, kmax = True, math.inf, 0
for trial in range(600):
    n = int(rng.integers(1, 6))
    G = rng.standard_normal((n, n)) + 1j * (trial % 2) * rng.standard_normal((n, n))
    mode = trial % 4
    if mode == 0:
        T = np.eye(n) + 10.0 ** rng.uniform(-5, 0) * G
    elif mode == 1:
        T = -0.5 * np.eye(n) + 10.0 ** rng.uniform(-6, -1) * G
    elif mode == 2:
        T = np.eye(n) + 10.0 ** rng.uniform(-4, 0) * np.triu(G, 1) if n > 1 else 0.3 * np.eye(1)
    else:
        Q_, _ = np.linalg.qr(G.real)
        T = (Q_ * np.cos(rng.uniform(0, 1, n) * 10.0 ** rng.uniform(-3, 0.5))) @ Q_.T
    for nm in NORMS:
        X, es = T.copy(), []
        for k in range(60):
            es.append(op_norms(np.eye(n) - X)[nm])
            if es[-1] >= 1.5:
                break
            X = 2 * X @ X - np.eye(n)
        reach_min, kmax = min(reach_min, max(es)), max(kmax, len(es) - 1)
        for K in range(1, len(es)):
            q = max(es[:K])
            if q < 1.5:
                ok_law &= es[0] <= (2 * (2 - q)) ** (-K) * es[K] * (1 + 1e-9) + 1e-13
check("dyadic_law_quantitative_form", ok_law)
check("every_tested_T_different_from_1_reaches_three_halves", reach_min >= 1.5 - 1e-9)

# scalars cos(2 pi j/m): integer form.  1 - cos(2 pi x) >= 3/2  iff  1/3 <= x mod 1 <= 2/3
ok_orb, eq_orders, total = True, set(), 0
for m in range(2, 601):
    for j in range(1, m):
        if math.gcd(j, m) != 1:
            continue
        total += 1
        x, hit, strict = j, False, False
        for _ in range(m.bit_length() + m):
            hit |= m <= 3 * x <= 2 * m
            strict |= m < 3 * x < 2 * m
            x = 2 * x % m
            if strict or x == 0 or x == j:
                break
        ok_orb &= hit
        if hit and not strict:
            eq_orders.add(m)
check("doubling_orbits_of_rational_angles_meet_middle_third_exact", ok_orb)
check("dyadic_supremum_is_exactly_three_halves_only_for_orders_3_times_powers_of_two",
      eq_orders == {3 * 2 ** i for i in range(8)})
meas["doubling_orbits"] = {"angles_tested": total, "orders_with_dyadic_supremum_exactly_three_halves": sorted(eq_orders)}

# sup over all n of 1 - cos(2 pi n j / m): 2 for even m, 1 + cos(pi/m) for odd m
ok_ord, sup_rows = True, {}
for m in range(2, 200):
    for j in (1, 2, m - 1, m // 2 + 1):
        if math.gcd(j, m) != 1:
            continue
        dist = min(abs(2 * (n * j % m) - m) for n in range(1, m + 1))
        ok_ord &= dist == (0 if m % 2 == 0 else 1)
    if m in (2, 3, 4, 5, 7, 9):
        sup_rows[m] = max(1 - math.cos(2 * math.pi * n / m) for n in range(1, m + 1))
        ok_ord &= abs(sup_rows[m] - (2 if m % 2 == 0 else 1 + math.cos(math.pi / m))) < 1e-12
check("supremum_over_finite_cyclic_orbits", ok_ord)
meas["supremum_over_orbit_of_order_m"] = sup_rows

# negative tests
check("negative_nonstrict_bound_three_halves_does_not_force_identity",
      max(abs(1 - x) for x in v[1:]) <= Fr(3, 2) and v[1] != 1)
vals0 = [1, 0]
for _ in range(50):
    vals0.append(-vals0[-2])
check("negative_bounded_sequence_alone_does_not_force_identity", max(map(abs, vals0)) == 1 and vals0[1] != 1)
seq2 = [1, 5]
for _ in range(50):
    seq2.append(10 * seq2[-1] - seq2[-2])
check("negative_homogeneity_of_the_norm_is_needed",
      max(int(1 - x != 0) for x in seq2[1:]) == 1 and seq2[1] != 1)
meas["idempotent_examples_norm_of_Q_and_supremum"] = qn
section_done("cosine_sequences")

# ---------------------------------------------------------------------------
# [3] Cosine functions of matrices
# ---------------------------------------------------------------------------
say("[3] cosine functions")


def cosine_function(A):
    """t -> C(t) = sum t^(2n) A^n / (2n)! as the corner of exp(t [[0,1],[A,0]])."""
    n = A.shape[0]
    B = np.zeros((2 * n, 2 * n), dtype=A.dtype)
    B[:n, n:] = np.eye(n)
    B[n:, :n] = A
    return lambda t: sla.expm(t * B)[:n, :n]


def series_C(A, t):
    S = term = np.eye(A.shape[0], dtype=A.dtype)
    for k in range(1, 80):
        term = term @ A * (t * t / ((2 * k) * (2 * k - 1)))
        S = S + term
    return S


gl_x, gl_w = np.polynomial.legendre.leggauss(40)


def W_of(C, t):
    """W(t) = integral over [0, t] of (t - s) C(s) ds, by Gauss-Legendre quadrature of C only."""
    s = t * (gl_x + 1) / 2
    return sum(w * (t - si) * C(si) for si, w in zip(s, gl_w)) * t / 2


def families():
    out = {}
    out["scalar_oscillating"] = np.array([[-1.0]])
    out["scalar_growing"] = np.array([[1.0]])
    out["nilpotent_2"] = np.array([[0.0, 5.0], [0.0, 0.0]])
    out["jordan_4"] = -np.eye(4) + 3 * np.eye(4, k=1)
    out["jordan_4_growing"] = 2 * np.eye(4) + 4 * np.eye(4, k=1)
    G = rng.standard_normal((5, 5)); out["random_real_5"] = 3 * G
    G = rng.standard_normal((6, 6)) + 1j * rng.standard_normal((6, 6)); out["random_complex_6"] = G
    G = rng.standard_normal((6, 6)); out["symmetric_negative_6"] = -G @ G.T
    S = np.eye(4) + 2 * np.triu(rng.standard_normal((4, 4)), 1)
    out["non_normal_oscillating_4"] = S @ np.diag([-1.0, -4.0, -9.0, -25.0]) @ np.linalg.inv(S)
    out["second_difference_12"] = 12.0 * (np.eye(12, k=1) + np.eye(12, k=-1) - 2 * np.eye(12))
    return out


fam = families()
err = dict.fromkeys(("dalembert", "multiples", "series", "square_root", "W_identity", "generator",
                     "reconstruction", "resolvent_identity"), 0.0)
ok_orbit = ok_prod = ok_trip = ok_cosh = ok_branch = ok_sqb = True
decay_dev, gen_order = 0.0, []
sq_table, tested_zero_two = {}, 0
for name, A in fam.items():
    n = A.shape[0]
    C, one = cosine_function(A), np.eye(n)
    nA = op_norms(A)
    for _ in range(6):
        t, s = rng.uniform(-1.2, 1.2, 2)
        ref = 2 * C(t) @ C(s)
        sc = 1 + np.linalg.norm(C(t)) * np.linalg.norm(C(s))
        err["dalembert"] = max(err["dalembert"], np.linalg.norm(C(t + s) + C(t - s) - ref) / sc)
        err["series"] = max(err["series"], np.linalg.norm(C(t) - series_C(A, t)) / np.linalg.norm(C(t)))
        Ct = cheb_list(C(t / 4), 9)
        for k in (2, 3, 5, 9):
            big = sum(abs(a) * np.linalg.norm(C(t / 4), 2) ** i for i, a in enumerate(TP[k]))
            err["multiples"] = max(err["multiples"], np.linalg.norm(Ct[k] - C(k * t / 4)) / big)
    h = 0.4 / math.sqrt(max(nA["l2"], 1.0))
    a = np.linalg.solve(W_of(C, h), C(h) - one)
    err["generator"] = max(err["generator"], np.linalg.norm(a - A) / np.linalg.norm(A))
    for t in (0.3, 0.7, 1.1):
        Wt = W_of(C, t)
        err["W_identity"] = max(err["W_identity"], np.linalg.norm(W_of(C, h) @ (C(t) - one) - Wt @ (C(h) - one))
                                / (np.linalg.norm(Wt) * np.linalg.norm(C(h) - one)))
        err["reconstruction"] = max(err["reconstruction"], np.linalg.norm(one + a @ Wt - C(t)) / np.linalg.norm(C(t)))
        lam = complex(rng.uniform(0.5, 2), rng.uniform(-4, 4))
        nodes = t * (gl_x + 1) / 2
        S = sum(w * np.sinh(lam * (t - si)) * C(si) for si, w in zip(nodes, gl_w)) * t / 2
        lhs = (lam ** 2 * one - A) @ S
        rhs = lam * (np.cosh(lam * t) * one - C(t))
        err["resolvent_identity"] = max(err["resolvent_identity"], np.linalg.norm(lhs - rhs)
                                        / (np.linalg.norm(lam ** 2 * one - A) * np.linalg.norm(S) + np.linalg.norm(rhs)))
    d1, d2 = (np.linalg.norm(2 * (C(u) - one) / u ** 2 - A) for u in (h, h / 2))
    if np.linalg.norm(A @ A) > 1e-12:
        gen_order.append(d1 / d2)
    for nm in NORMS:
        e = lambda t: op_norms(one - C(t))[nm]
        for t in (0.1, 0.5, 1.0):
            ok_cosh &= e(t) <= math.cosh(t * math.sqrt(nA[nm])) - 1 + 1e-10 * (1 + e(t))
        ts = np.linspace(0, 4 / math.sqrt(max(min(nA.values()), 0.1)), 400)
        es = np.array([e(t) for t in ts])

        def first_time(level):
            i = int(np.argmax(es >= level))
            if i == 0:
                return None
            lo, hi = ts[i - 1], ts[i]
            for _ in range(60):
                mid = (lo + hi) / 2
                lo, hi = (lo, mid) if e(mid) >= level else (mid, hi)
            return lo

        t0 = first_time(1.49)
        orb = [e(t0 / 2 ** k) for k in range(11)]
        q = max(orb)
        kap = 1 / (2 * (2 - q))
        ok_orbit &= q < 1.5 and all(orb[k] <= kap ** k * orb[0] * (1 + 1e-9) for k in range(11))
        prod_ = 1.0
        for k in range(10):
            prod_ /= 1 - orb[k + 1] / 2
            ok_prod &= orb[k + 1] <= orb[0] * 4.0 ** (-(k + 1)) * prod_ * (1 + 1e-6)
        decay_dev = max(decay_dev, abs(orb[8] / orb[9] - 4))
        for t in (t0, 0.6 * t0, 0.2 * t0):
            ok_trip &= e(3 * t) >= max(3 - 2 * e(t), 0) ** 2 * e(t) * (1 - 1e-9) - 1e-12
        for level in (1.6, 1.8, 1.95, 1.99):
            t2 = first_time(level)
            if t2 is None:
                continue
            Eh = one - C(t2 / 2)
            rad = max(abs(np.linalg.eigvals(Eh)))
            ok_branch &= rad < 1
            u = np.zeros_like(Eh)
            x = (one - C(t2)) / 2
            for _ in range(4000):
                un = (x + u @ u) / 2
                if np.linalg.norm(un - u) < 1e-16:
                    break
                u = un
            err["square_root"] = max(err["square_root"], np.linalg.norm(un - Eh) / (1 + np.linalg.norm(Eh)))
            bound = 1 - math.sqrt(1 - e(t2) / 2)
            ok_sqb &= e(t2 / 2) <= bound + 1e-9 and bound < 1
            tested_zero_two += 1
            sq_table.setdefault(str(level), []).append(e(t2 / 2) / bound)
meas["cosine_functions"] = {"families": {k: A.shape[0] for k, A in fam.items()}, "relative_errors": err,
                            "second_difference_error_ratio_when_t_is_halved": gen_order,
                            "largest_deviation_of_the_decay_ratio_from_4": decay_dev}
for key, tol in (("dalembert", 1e-11), ("multiples", 1e-11), ("series", 1e-11), ("W_identity", 1e-11),
                 ("generator", 1e-10), ("reconstruction", 1e-9), ("resolvent_identity", 1e-11), ("square_root", 1e-7)):
    check("cosine_function_" + key, err[key] <= tol)
check("doubling_orbit_geometric_bound", ok_orbit)
check("doubling_orbit_quadratic_decay_with_product_constant", ok_prod)
check("doubling_orbit_decay_ratio_tends_to_4", decay_dev < 1e-2)
check("second_differences_converge_to_generator_with_order_two", all(3.7 < x < 4.3 for x in gen_order))
check("norm_bound_by_hyperbolic_cosine", ok_cosh)
check("tripling_lower_bound", ok_trip)
check("zero_two_spectral_radius_below_one_at_half_time", ok_branch)
check("zero_two_square_root_bound", ok_sqb)
it, x = [], 1.99
for _ in range(6):
    x = 1 - math.sqrt(1 - x / 2); it.append(x)
meas["zero_two"] = {"cases": tested_zero_two,
                    "range_of_ratio_to_bound_by_level": {k: [min(w), max(w)] for k, w in sq_table.items()},
                    "iteration_of_the_bound_from_1.99": it}
t = 5.0
branch = [1 - math.cos(t / 2), 1 - math.sqrt(1 - (1 - math.cos(t)) / 2)]
check("negative_square_root_formula_needs_the_spectral_condition",
      1 - math.cos(t) < 1 and branch[0] > 1.8 and branch[1] < 0.2)

# the set F_{q,N} = {x : 1 - cos(2 pi n x) <= q, 1 <= n <= N} shrinks to fractions of small odd order
circle, ok_circle = {}, True
xg = (np.arange(400003) + 0.5) / 400003
for q in (1.5, 1.7, 1.85, 1.95):
    orders = [m for m in range(1, 400, 2) if (0 if m == 1 else 1 + math.cos(math.pi / m)) <= q + 1e-12]
    pts = sorted({Fr(j, m) for m in orders for j in range(m + 1)})
    ok_circle &= all(1 - math.cos(2 * math.pi * n * float(p)) <= q + 1e-9 for p in pts for n in range(1, 400))
    pf = np.array([float(p) for p in pts])
    alive, rows = np.ones(len(xg), bool), {}
    for n in range(1, 513):
        idx = np.nonzero(alive)[0]
        alive[idx] = 1 - np.cos(2 * np.pi * n * xg[idx]) <= q
        if n in (8, 32, 128, 512):
            y = xg[alive]
            i = np.clip(np.searchsorted(pf, y), 1, len(pf) - 1)
            rows[n] = float(np.minimum(abs(y - pf[i - 1]), abs(y - pf[i])).max())
    circle[str(q)] = {"odd_orders": orders, "largest_distance_by_N": rows}
    ok_circle &= rows[512] <= rows[128] <= rows[32] <= rows[8] and rows[512] < 1 / 512
check("circle_sets_shrink_to_points_of_small_odd_order", ok_circle)
meas["circle_sets"] = circle

# diagonal example C(t) e_k = cos(k t) e_k on l_2: value at t = 2 pi p/m is max_k (1 - cos(2 pi k p/m))
ok_diag = True
for k in range(1, 2001):
    ok_diag &= abs(1 - math.cos(k * (math.pi / k))) == 2.0
for m in range(2, 120):
    for p in range(1, m):
        if math.gcd(p, m) == 1:
            dist = min(abs(2 * (k * p % m) - m) for k in range(1, m + 1))
            ok_diag &= dist == m % 2
check("diagonal_example_value_2_at_pi_over_k_and_exact_orders", ok_diag)
kk = np.arange(1, 200001)
irr = [float((1 - np.cos(kk * t)).max()) for t in (1.0, 0.1, 0.01, math.sqrt(2) / 1000)]
check("diagonal_example_close_to_2_at_times_not_commensurable_with_pi", min(irr) > 2 - 1e-6)
trunc = {}
for K in (10, 100, 1000):
    trunc[K] = [float((1 - np.cos(np.arange(1, K + 1) * t)).max()) for t in (0.5, 0.05, 0.005, 0.0005)]
check("finite_sections_of_diagonal_example_are_norm_continuous",
      all(w[-1] <= (K * 0.0005) ** 2 / 2 + 1e-15 for K, w in trunc.items()))
meas["diagonal_example"] = {"first_200000_coordinates_at_t_1_0.1_0.01_sqrt2/1000": irr,
                            "finite_sections_at_t_0.5_0.05_0.005_0.0005": trunc}

# global law: for A != 0 the supremum over all t is at least 2 (explicit times)
glob = {}
for name, A in fam.items():
    ev = np.linalg.eigvals(A)
    C = cosine_function(A)
    neg = [z.real for z in ev if abs(z.imag) < 1e-9 and z.real < -1e-9]
    if name.startswith("jordan_4") and not name.endswith("growing"):
        neg = [-1.0]
    times = [math.pi / math.sqrt(-neg[0])] if neg else [1.0 * k for k in range(1, 13)]
    glob[name] = max(op_norms(np.eye(A.shape[0]) - C(t))["l2"] for t in times)
check("global_law_every_nonzero_generator_reaches_2", min(glob.values()) >= 2 - 1e-9)
meas["global_supremum_lower_estimates"] = {k: min(x, 1e6) for k, x in glob.items()}
section_done("cosine_functions")

# ---------------------------------------------------------------------------
# [4] Exact Walsh calculus on {-1,1}^m
# ---------------------------------------------------------------------------
say("[4] Walsh calculus")


def weights(m):
    w = np.zeros(1, dtype=np.int64)
    for _ in range(m):
        w = np.concatenate([w, w + 1])
    return w


def fwht(a):
    """Unnormalised Walsh transform along axis 0 (works for exact entries)."""
    a = a.copy()
    n, h = a.shape[0], 1
    while h < n:
        b = a.reshape((n // (2 * h), 2, h) + a.shape[1:])
        x, y = b[:, 0].copy(), b[:, 1].copy()
        b[:, 0], b[:, 1] = x + y, x - y
        h *= 2
    return a


def walsh_matrix(m):
    H = np.array([[1]], dtype=object)
    for _ in range(m):
        H = np.block([[H, H], [H, -H]])
    return H


def coord_average(m, mask):
    """E_A: average over the coordinates in A, as an exact matrix."""
    n, k = 2 ** m, bin(mask).count("1")
    return np.array([[Fr(1, 2 ** k) if (i ^ j) & ~mask == 0 else Fr(0) for j in range(n)] for i in range(n)], dtype=object)


def P_matrix(m, r):
    M = np.array([[Fr(1)]], dtype=object)
    b = np.array([[(1 + r) / 2, (1 - r) / 2], [(1 - r) / 2, (1 + r) / 2]], dtype=object)
    for _ in range(m):
        M = np.kron(M, b)
    return M


ok_walsh = ok_semi = ok_mix = ok_rad = ok_numb = ok_interp = ok_poly = ok_mixk = True
for m in range(1, 6):
    n, w, H = 2 ** m, weights(m), walsh_matrix(m)
    ok_walsh &= same(H.dot(H), n * ident(n))
    rs = [Fr(0), Fr(1, 3), Fr(1, 2), Fr(7, 8), Fr(1)]
    Ps = {r: P_matrix(m, r) for r in rs}
    for r, P in Ps.items():
        ok_walsh &= same(P.dot(H), H * np.array([r ** int(s) for s in w], dtype=object)[None, :])
        ok_semi &= same(P.dot(Ps[Fr(1, 2)]), P_matrix(m, r / 2))
        ok_semi &= all(sum(row_) == 1 and min(row_) >= 0 for row_ in P) and same(P, P.T)
        if m <= 4:
            mix = sum(r ** (m - bin(A).count("1")) * (1 - r) ** bin(A).count("1") * coord_average(m, A) for A in range(n))
            ok_mix &= same(P, mix)
        for k in (1, 2, 3):
            Df, Q = ident(n) - P, 0 * P
            pw = ident(n)
            for j in range(k):
                Q = Q + 2 ** (k - 1 - j) * pw
                pw = pw.dot(Df)
            ok_poly &= same(2 ** k * ident(n) - pw, (ident(n) + P).dot(Q))
    Rad = np.array([[Fr(m - 2 * bin(i ^ j).count("1"), n) for j in range(n)] for i in range(n)], dtype=object)
    ok_rad &= same(Rad.dot(Rad), Rad) and same(Rad.dot(H), H * np.array([int(s == 1) for s in w], dtype=object)[None, :])
    Nop = sum(ident(n) - coord_average(m, 1 << j) for j in range(m))
    ok_numb &= same(Nop.dot(H), H * np.array([int(s) for s in w], dtype=object)[None, :])
    nodes = [Fr(i, m + 1) for i in range(m + 1)]
    acc = 0 * Rad
    for i, ri in enumerate(nodes):
        poly, den = [Fr(1)], Fr(1)
        for j, rj in enumerate(nodes):
            if j != i:
                poly, den = pmul(poly, [-rj, Fr(1)]), den * (ri - rj)
        acc = acc + (poly[1] / den) * P_matrix(m, ri)
    ok_interp &= same(acc, Rad)
    if m <= 3:
        r = Fr(2, 5)
        p = [r ** (m - bin(A).count("1")) * (1 - r) ** bin(A).count("1") for A in range(n)]
        Es = [ident(n) - coord_average(m, A) for A in range(n)]
        mix = sum(p[A] * p[B] * Es[A].dot(Es[B]) for A in range(n) for B in range(n))
        Df = ident(n) - P_matrix(m, r)
        ok_mixk &= same(mix, Df.dot(Df)) and sum(p) == 1
check("walsh_functions_are_eigenvectors_of_P_exact", ok_walsh)
check("P_is_a_markov_semigroup_exact", ok_semi)
check("P_is_a_mixture_of_coordinate_averages_exact", ok_mix)
check("squared_defect_is_a_mixture_of_projection_products_exact", ok_mixk)
check("first_order_projection_exact", ok_rad)
check("number_operator_exact", ok_numb)
check("first_order_projection_by_interpolation_exact", ok_interp)
check("defect_resolvent_factorisation_exact", ok_poly)
ok_big = True
for m in (8, 10, 12):
    f = np.array(rng.integers(-99, 100, 2 ** m).tolist(), dtype=object)
    w = weights(m)
    F = fwht(f)
    ok_big &= same(fwht(F), 2 ** m * f)
    R1 = fwht(np.where(w == 1, F, 0))
    R2 = sum(e * int(np.dot(e, f)) for e in [np.array([1 - 2 * ((i >> j) & 1) for i in range(2 ** m)], dtype=object) for j in range(m)])
    ok_big &= same(R1, R2)
check("walsh_transform_and_first_order_projection_on_integer_data_exact", ok_big)

# Discrete root-of-unity isolation of Rad_1 with symmetric representatives
fe, alias = 0.0, []
for m in (0, 1, 3, 8, 20, 50):
    s = np.arange(m + 1)
    for a in (0.1, 1.0, 2.5):
        for L in (max(m, 2), m + 2, 3 * m + 2):
            cj = np.array([j if 2 * j < L else j - L for j in range(L)])
            th = 2 * np.pi * cj / L
            mult = (np.exp(a - 1j * th)[:, None] * np.exp(-(a - 1j * th)[:, None] * s[None, :])).mean(0)
            fe = max(fe, np.abs(mult - (s == 1)).max())
        if m >= 3 and a * (m - 1) < 12:
            L = m - 1
            th = 2 * np.pi * np.arange(L) / L
            mult = (np.exp(a - 1j * th)[:, None] * np.exp(-(a - 1j * th)[:, None] * s[None, :])).mean(0)
            alias.append(abs(np.abs(mult - (s == 1)).max() / math.exp(-a * L) - 1))
check("first_order_projection_as_mean_over_vertical_segment", fe < 1e-10)
check("negative_too_few_nodes_give_aliasing", max(alias) < 1e-6)
meas["mean_formula"] = {"largest_multiplier_error": fe}

# Half-plane split identity: (1 + P_{t_0}) R(lambda) = int_0^{t_0} e^{-lambda u} P_u du + (1 - c) P_{t_0} R(lambda)
ok_hp_split = True
for m in (1, 3, 7, 15):
    s = np.arange(m + 1, dtype=float)
    for sig in (1e-4, 1e-2, 0.2, 1.5):
        for tau in (0.1, 1.0, 5.0, -3.0):
            lam = complex(sig, tau)
            t0 = math.pi / abs(tau)
            c = math.exp(-sig * t0)
            R_s = 1.0 / (lam + s)
            P_t0 = np.exp(-t0 * s)
            int_s = (1.0 - np.exp(-(lam + s) * t0)) / (lam + s)
            lhs = (1.0 + P_t0) * R_s
            rhs = int_s + (1.0 - c) * P_t0 * R_s
            ok_hp_split &= np.max(np.abs(lhs - rhs)) < 1e-12
check("half_plane_resolvent_split_around_1_plus_P_exact", ok_hp_split)

# contraction of P_t on L^p(Omega_m; X) for several X
wc, viol = 0.0, 0.0
for trial in range(400):
    m, d = int(rng.integers(1, 8)), int(rng.integers(1, 7))
    f = rng.standard_normal((2 ** m, d)) * 10.0 ** rng.uniform(-1, 1, (2 ** m, 1))
    r = rng.uniform(0, 1)
    g = fwht(fwht(f) * (r ** weights(m))[:, None]) / 2 ** m
    g2 = fwht(fwht(f) * ((1 / max(r, 0.2)) ** weights(m))[:, None]) / 2 ** m
    for px in (1, 1.5, 2, np.inf):
        for p in (1, 1.5, 2, 4):
            nf, ng, n2 = (np.mean(np.linalg.norm(h, px, axis=1) ** p) ** (1 / p) for h in (f, g, g2))
            wc, viol = max(wc, ng / nf), max(viol, n2 / nf)
check("P_is_a_contraction_on_vector_valued_spaces", wc <= 1 + 1e-12)
check("negative_inverse_of_P_is_not_a_contraction", viol > 1.5)
section_done("walsh_calculus")

# ---------------------------------------------------------------------------
# [5] Sign averages, rotational complexification, and commuting projections
# ---------------------------------------------------------------------------
say("[5] sign averages, rotational complexification, commuting projections")


def signs(k):
    return np.array(list(product((1, -1), repeat=k)), dtype=float)


def beta(eta, k):
    return min(3 * eta / 2 ** (k + 2), eta ** 2 / (4 * k ** 2))


# Rotational complexification norm on X x X by 64-point trapezoidal quadrature (exact on degree-2 trig)
psi_grid = 2 * np.pi * np.arange(512) / 512
cos_psi, sin_psi = np.cos(psi_grid)[:, None], np.sin(psi_grid)[:, None]


def rot_norm(x, y, px):
    rot = cos_psi * x[None, :] - sin_psi * y[None, :]
    n2 = np.linalg.norm(rot, px, axis=1) ** 2
    return math.sqrt(2.0 * float(np.mean(n2)))


ok_rot = True
sharp_ub_ratio = 0.0
for trial in range(120):
    d = int(rng.integers(2, 7))
    px = (1, 1.25, 1.5, 2, np.inf)[trial % 5]
    x = rng.standard_normal(d)
    y = rng.standard_normal(d) if trial > 0 else np.zeros(d)
    if trial == 1:
        px, x, y = 1, np.array([1.0, 0.0]), np.array([0.0, -1.0])
    np_xy = rot_norm(x, y, px)
    nx, ny = float(np.linalg.norm(x, px)), float(np.linalg.norm(y, px))
    c = complex(rng.standard_normal(), rng.standard_normal())
    cx = c.real * x - c.imag * y
    cy = c.real * y + c.imag * x
    np_cxy = rot_norm(cx, cy, px)
    ok_rot &= abs(np_cxy - abs(c) * np_xy) <= 1e-3 * (1 + abs(c) * np_xy)
    ok_rot &= max(nx, ny) <= np_xy * (1 + 1e-3)
    ub = math.sqrt(1 + 2 / math.pi) * math.sqrt(nx ** 2 + ny ** 2)
    ok_rot &= np_xy <= ub * (1 + 1e-3)
    if nx ** 2 + ny ** 2 > 0:
        sharp_ub_ratio = max(sharp_ub_ratio, np_xy / ub)
check("rotational_complexification_homogeneity_and_comparison", ok_rot and sharp_ub_ratio > 0.999)

worst, n_t, small_eta, ok_min = math.inf, 0, 0, True
for trial in range(12000):
    k = int(rng.integers(2, 6)); d = int(rng.integers(1, 9)); px = (1, 1.1, 1.5, 2, np.inf)[trial % 5]
    if trial % 3 == 0:
        X = rng.standard_normal((k, d))
    else:
        d = max(d, k)
        X = np.eye(k, d) if px <= 2 else np.sign(signs(k)).T[:, :]
        X = X * (1 + 10.0 ** rng.uniform(-4, -0.3) * rng.standard_normal((k, 1)))
        X = X + 10.0 ** rng.uniform(-5, -0.5) * rng.standard_normal(X.shape)
    nx = np.linalg.norm(X, px, axis=1)
    X = X * math.sqrt(k / np.sum(nx ** 2)); nx = np.linalg.norm(X, px, axis=1)
    v_ = np.linalg.norm(signs(k) @ X, px, axis=1)
    eta = 1 - v_.min() / (k * nx.max())
    gap = 1 - np.mean(v_ ** 2) / k ** 2
    n_t += 1
    if eta > 1e-6:
        worst = min(worst, gap / beta(eta, k)); small_eta += eta < 0.1
    if px <= 2:
        ok_min &= v_.min() / nx.max() <= k ** (1 / px) * (1 + 1e-12)
check("sign_average_lemma_tuplewise", worst >= 1 - 1e-6)
check("l_p_unit_ball_minimal_sign_sum_at_most_k_to_the_1_over_p", ok_min)
meas["sign_averages"] = {"tuples": n_t, "tuples_with_eta_below_0.1": int(small_eta), "smallest_ratio_gap_to_beta": worst}

ok_lift, lift_max = True, 0.0
for trial in range(400):
    k, m, d, p = int(rng.integers(2, 5)), int(rng.integers(1, 5)), int(rng.integers(2, 7)), (1.25, 1.5, 2)[trial % 3]
    Z = rng.standard_normal((k, 2 ** m, d)) * 10.0 ** rng.uniform(-1, 1, (k, 2 ** m, 1))
    if trial % 2:
        Z = np.eye(k, max(d, k))[:, None, :] * rng.choice((1.0, -1.0), (k, 2 ** m, 1)) + 1e-2 * rng.standard_normal((k, 2 ** m, max(d, k)))
    nz = np.sqrt(np.mean(np.linalg.norm(Z, p, axis=2) ** 2, axis=1))
    Z /= nz[:, None, None]
    val = np.sqrt(np.mean(np.linalg.norm(np.tensordot(signs(k), Z, 1), p, axis=2) ** 2, axis=1)).min()
    eta = 1 - k ** (1 / p - 1)
    ok_lift &= val <= math.sqrt(1 - beta(eta, k)) * k * (1 + 1e-12)
    lift_max = max(lift_max, val / k ** (1 / p))
check("B_convexity_constant_for_vector_valued_functions", ok_lift)

proj_rows, ok_proj, nontriv = [], True, 0


def avg_measure(m, mask):
    a = np.zeros(2 ** m, dtype=object); a[:] = 0
    idx = np.arange(2 ** m)
    a[(idx & ~mask) == 0] = 2 ** (m - bin(mask).count("1"))
    return a


cases = []
for k, s in ((1, 3), (1, 8), (2, 2), (2, 4), (2, 6), (3, 3), (3, 4), (4, 3)):
    cases.append(("disjoint", k * s, [((1 << s) - 1) << (s * j) for j in range(k)]))
cases.append(("overlapping", 10, [(1 << 7) - 1, ((1 << 7) - 1) << 3]))
cases.append(("overlapping", 12, [(1 << 8) - 1, ((1 << 8) - 1) << 2, ((1 << 8) - 1) << 4]))
cases.append(("nested", 10, [(1 << 4) - 1, (1 << 10) - 1]))
cases.append(("equal", 8, [255, 255]))
for kind, m, masks in cases:
    k, n = len(masks), 2 ** m
    mult = np.array([1] * n, dtype=object)
    for A in masks:
        mult = mult * np.where((np.arange(n) & A) == 0, 0, 1)
    tv = Fr(int(sum(abs(x) for x in fwht(mult))), n)
    if kind == "disjoint":
        ok_proj &= tv == (2 * (1 - Fr(1, 2 ** (m // k)))) ** k
    ms = [avg_measure(m, A) for A in masks]
    mn = min(Fr(int(sum(abs(x) for x in sum(th * a for th, a in zip(sg, ms)))), n) for sg in product((1, -1), repeat=k) if sg[0] == 1)
    delta = 2 ** k - tv
    ok_proj &= mn >= k * (1 - delta)
    nontriv += delta < 1
    proj_rows.append({"sets": kind, "m": m, "k": k, "norm_of_product": float(tv), "two_to_k": 2 ** k,
                      "min_norm_of_signed_sum": float(mn), "lower_bound": float(k * (1 - delta))})
check("commuting_projection_inequality_exact_in_l_1_valued_functions", ok_proj and nontriv >= 5)

ok_pp, n_non = True, 0
for trial in range(300):
    k, s = ((1, 5), (1, 8), (2, 4), (2, 5), (3, 4))[trial % 5]
    m = k * s
    p = (1.0, 1.005, 1.02, 1.05)[int(rng.integers(0, 4))]
    g = np.zeros(2 ** m); g[0] = 1
    g = g + 10.0 ** rng.uniform(-6, -2.5) * rng.standard_normal(2 ** m)
    g /= np.linalg.norm(g, p)
    masks = [((1 << s) - 1) << (s * j) for j in range(k)]
    F, idx = fwht(g), np.arange(2 ** m)
    y, zs = F.copy(), []
    for A in masks:
        keep = (idx & A) == 0
        zs.append(fwht(np.where(keep, F, 0)) / 2 ** m)
        y = np.where(keep, 0, y)
    delta = 2 ** k - np.linalg.norm(fwht(y) / 2 ** m, p)
    mn = min(np.linalg.norm(sum(a * z for a, z in zip(sg, zs)), p) for sg in product((1, -1), repeat=k))
    ok_pp &= mn >= k * (1 - delta) - 1e-12
    n_non += delta < 1
check("commuting_projection_inequality_for_l_p_near_1", ok_pp and n_non >= 30)

tab = {}
ok_b = True
for p in (1.1, 1.25, 1.5, 2.0):
    for k in (2, 3, 4, 8):
        eta = 1 - k ** (1 / p - 1)
        b = beta(eta, k)
        ok_b &= 2 ** (k * (2 / p - 1)) <= 2 ** k - b / 2
        tab[f"p={p},k={k}"] = {"eta": eta, "beta": b, "log10_resolvent_constant_k_2^k/beta": math.log10(k * 2 ** k / b)}
check("abstract_defect_bound_consistent_with_interpolation_bound", ok_b)
meas["commuting_projections"] = {"exact_cases": proj_rows, "l_p_cases_in_nontrivial_range": n_non, "constants": tab}
check("negative_idempotence_is_needed", np.linalg.norm(np.linalg.matrix_power(np.eye(2) + np.eye(2), 3), 2) == 8.0)
check("negative_l_1_valued_products_approach_2_to_the_k", max(x["norm_of_product"] / x["two_to_k"] for x in proj_rows if x["k"] == 2) > 0.96)
section_done("sign_averages_and_projections")

# ---------------------------------------------------------------------------
# [6] Defect ||(1 - P_t)^N||
# ---------------------------------------------------------------------------
say("[6] defect")


def tv_exact(m, N, r):
    """sum of |kernel of (1 - P)^N| for rational r = a/b, exact."""
    a, b = r.numerator, r.denominator
    den = 2 * b ** N
    u = [b ** (N - i) * (b ** i - a ** i) for i in range(N + 1)]
    w_ = [b ** (N - i) * (b ** i + a ** i) for i in range(N + 1)]
    cf = [(-1) ** i * math.comb(N, i) for i in range(N + 1)]
    pw = [w_[i] ** m for i in range(N + 1)]
    tot = 0
    for j in range(m + 1):
        tot += math.comb(m, j) * abs(sum(c * x for c, x in zip(cf, pw)))
        if j < m:
            pw = [pw[i] // w_[i] * u[i] if u[i] else 0 for i in range(N + 1)]
    return Fr(tot, den ** m)


def tv_float(m, N, t):
    j = np.arange(m + 1)
    lb = gammaln(m + 1) - gammaln(j + 1) - gammaln(m - j + 1)
    s = np.zeros(m + 1)
    for i in range(N + 1):
        if i == 0:
            term = (j == 0).astype(float)
        else:
            ri = math.exp(-i * t)
            term = np.exp(lb + j * math.log((1 - ri) / 2) + (m - j) * math.log((1 + ri) / 2))
        s += (-1) ** i * math.comb(N, i) * term
    return float(np.abs(s).sum())


def best_t(m, N):
    g = np.exp(np.linspace(math.log(1e-4), math.log(20), 500))
    val = [tv_float(m, N, t) for t in g]
    i = int(np.argmax(val))
    lo, hi = g[max(i - 1, 0)], g[min(i + 1, len(g) - 1)]
    fine = np.linspace(lo, hi, 201)
    val = [tv_float(m, N, t) for t in fine]
    i = int(np.argmax(val))
    return float(fine[i]), val[i]


ok_rf = ok_tri = True
for m in range(1, 9):
    w = weights(m)
    for N in (1, 2, 3):
        for r in (Fr(1, 5), Fr(1, 2), Fr(9, 10)):
            lam = np.array([(1 - r ** int(s)) ** N for s in range(m + 1)], dtype=object)[w]
            tv = sum(abs(x) for x in fwht(lam)) / 2 ** m
            ok_rf &= tv == tv_exact(m, N, r) and abs(float(tv) - tv_float(m, N, -math.log(r))) < 1e-12
            ok_tri &= tv <= 2 ** N
        r = Fr(1, 3)
    ok_tri &= tv_exact(m, 1, r) == 2 * (1 - ((1 + r) / 2) ** m)
check("radial_formula_for_defect_exact", ok_rf)
check("defect_at_most_2_to_the_N_and_first_order_closed_form_exact", ok_tri)

dv = 0.0
for m in (2, 4, 6):
    n, w = 2 ** m, weights(m)
    for N in (1, 2, 3):
        t = best_t(m, N)[0]
        g = fwht(fwht(np.eye(n)) * ((1 - np.exp(-t * w)) ** N)[:, None]) / n
        dv = max(dv, abs(math.sqrt(np.mean(np.abs(g).sum(1) ** 2)) - tv_float(m, N, t)))
check("l_1_valued_defect_attained_on_basis_function", dv < 1e-12)

defect_l1, exact_cert = {}, {}
for m in (1, 2, 4, 6, 8, 16, 64, 256, 1024, 4096):
    defect_l1[m] = {}
    for N in (1, 2, 3, 4):
        t, val = best_t(m, N)
        defect_l1[m][N] = {"t": t, "norm": val, "fraction_of_2^N": val / 2 ** N}
for m in (8, 256, 1024):
    for N in (1, 2, 3):
        r = Fr(round(math.exp(-defect_l1[m][N]["t"]) * 64), 64)
        r = min(max(r, Fr(1, 64)), Fr(63, 64))
        x = tv_exact(m, N, r)
        exact_cert[f"m={m},N={N}"] = {"r": str(r), "norm": float(x), "fraction_of_2^N": float(x / 2 ** N)}
check("exact_rational_values_do_not_exceed_floating_maximum",
      all(x["norm"] <= defect_l1[int(k.split(",")[0][2:])][int(k[-1])]["norm"] + 1e-9 for k, x in exact_cert.items()))
check("l_1_valued_defect_approaches_2_to_the_N_for_large_m_exact_values",
      all(exact_cert[f"m=1024,N={N}"]["fraction_of_2^N"] > 0.99 for N in (1, 2, 3)))
need = {}
for N in (1, 2, 3, 4):
    for frac in (0.9, 0.99):
        lo, hi = 1, 8192
        while lo < hi:
            mid = (lo + hi) // 2
            lo, hi = (lo, mid) if best_t(mid, N)[1] >= frac * 2 ** N else (mid + 1, hi)
        need[f"N={N},fraction={frac}"] = lo
vals = [[defect_l1[m][N]["norm"] for m in defect_l1] for N in (1, 2, 3, 4)]
check("l_1_valued_defect_nondecreasing_in_m", all(b >= a - 1e-9 for v_ in vals for a, b in zip(v_, v_[1:])))
small_t = {N: [tv_float(8, N, t) for t in (1e-1, 1e-2, 1e-3, 1e-4)] for N in (1, 2, 3)}
check("defect_tends_to_0_with_t_for_fixed_m", all(v_[-1] <= (2 * 8 * 1e-4) ** N for N, v_ in small_t.items()))
fixed_t = [tv_float(m, 1, 0.01) for m in (10, 100, 1000, 10000)]
check("negative_norm_continuity_at_0_is_not_uniform_in_m", fixed_t[0] < 0.1 and fixed_t[-1] > 2 - 1e-9)


def dual_map(g, p):
    if p == 1:
        return np.abs(g).sum(1, keepdims=True) * np.sign(g)
    if np.isinf(p):
        a = np.abs(g); i = a.argmax(1); out = np.zeros_like(g); rw = np.arange(len(g))
        out[rw, i] = g[rw, i]
        return out
    a = np.abs(g)
    nr = (a ** p).sum(1, keepdims=True) ** (1 / p)
    with np.errstate(divide="ignore", invalid="ignore"):
        return np.where(nr > 0, nr * (a / nr) ** (p - 1) * np.sign(g), 0.0)


def mixed_norm(g, p):
    return math.sqrt(np.mean(np.linalg.norm(g, p, axis=1) ** 2))


def power_estimate(apply, f, p, iters):
    q, best = (np.inf if p == 1 else p / (p - 1)), 0.0
    for _ in range(iters):
        f = f / mixed_norm(f, p)
        g = apply(f)
        best = max(best, mixed_norm(g, p))
        f = dual_map(apply(dual_map(g, p)), q)
        if not np.any(f):
            break
    return best


def group_kernel_matrix(m, lam):
    k = fwht(lam[weights(m)].astype(float)) / 2 ** m
    idx = np.arange(2 ** m)
    return k[idx[:, None] ^ idx[None, :]]


PS = (1.0, 1.25, 1.5, 2.0)
defect_lp, ok_up, ok_ex = {}, True, 0.0
for m in (2, 4, 6, 8):
    n = 2 ** m
    for N in (1, 2, 3):
        ts = sorted({defect_l1[m][N]["t"], 0.5, 3.0})
        ker = [(t, group_kernel_matrix(m, (1 - np.exp(-t * np.arange(m + 1))) ** N)) for t in ts]
        for p in PS:
            h = 2 / p - 1
            low, up = 0.0, 0.0
            for t, K in ker:
                est = 0.0
                for start in (np.eye(n), np.eye(n) + 0.3 * rng.standard_normal((n, n)), rng.standard_normal((n, n)),
                              np.repeat(1.0 - 2 * (weights(m)[:, None] % 2), n, axis=1)):
                    est = max(est, power_estimate(lambda f: K @ f, start, p, 12 if m == 8 else 25))
                upper = tv_float(m, N, t) ** h * ((1 - math.exp(-t * m)) ** N) ** (1 - h)
                ok_up &= est <= upper * (1 + 1e-10)
                if p in (1.0, 2.0):
                    ok_ex = max(ok_ex, (upper - est) / upper)
                low, up = max(low, est), max(up, upper)
            defect_lp[f"m={m},N={N},p={p}"] = {"lower_estimate": low, "upper_bound_at_tested_t": up,
                                               "uniform_upper_bound": 2 ** (N * h)}
check("l_p_defect_lower_estimates_below_proved_upper_bounds", ok_up)
check("power_iteration_recovers_exact_values_for_p_1_and_2", ok_ex < 1e-2)
meas["defect"] = {"l_1_maximum_over_t": defect_l1, "l_1_exact_rational_values": exact_cert,
                  "smallest_m_reaching_fraction_of_2^N": need, "l_1_m_8_at_t_0.1_0.01_0.001_0.0001": small_t,
                  "l_1_N_1_t_0.01_at_m_10_100_1000_10000": fixed_t, "l_p_valued": defect_lp,
                  "relative_shortfall_of_power_iteration_for_p_1_and_2": ok_ex}


def tv_multiplier(m, lam):
    tot = Fr(0)
    D = 1
    for x in lam:
        D = D * x.denominator // math.gcd(D, x.denominator)
    li = [int(x * D) for x in lam]
    for j in range(m + 1):
        poly = [1]
        for _ in range(j):
            poly = padd(pmul(poly, [1, -1]), [0])
        for _ in range(m - j):
            poly = pmul(poly, [1, 1])
        tot += math.comb(m, j) * abs(sum(a * b for a, b in zip(poly, li)))
    return tot / (D * 2 ** m)


res_rows = {}
for m in (2, 4, 8, 16, 32):
    res_rows[m] = max(float(tv_multiplier(m, [1 / (1 + r ** s) for s in range(m + 1)])) for r in (Fr(1, 4), Fr(1, 2), Fr(3, 4), Fr(7, 8)))
vals = list(res_rows.values())
check("l_1_valued_resolvent_at_minus_1_grows_with_m", all(b > a for a, b in zip(vals, vals[1:])))
lp_res = {str(p): 1 / (2 - 2 ** (2 / p - 1)) for p in PS[1:]}


def base(z, p):
    return (abs((1 + np.exp(-z)) / 2) ** p + abs((1 - np.exp(-z)) / 2) ** p) ** (1 / p)


im_rows = {str(p): {f"theta={th}": float(base(1j * th, p)) ** 40 for th in (0.1, 1.0)} for p in (1.0, 1.25, 1.5, 2.0)}
check("imaginary_times_exponential_growth_in_m_for_p_below_2",
      all(base(1j * th, p) > 1 + 1e-4 for p in (1.0, 1.25, 1.5) for th in (0.1, 0.5, 1.0)) and abs(base(1j, 2.0) - 1) < 1e-12)
moduli = np.exp(np.linspace(math.log(1e-6), math.log(3.0), 400))
check("no_uniform_sector_for_l_1_valued_functions", all(base(moduli * np.exp(1j * ph), 1.0).max() > 1 for ph in (0.01, 0.1, 0.5)))
crit = {}
for p in (1.1, 1.25, 1.5, 1.9):
    lo, hi = 0.0, math.pi / 2
    for _ in range(40):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if base(moduli * np.exp(1j * mid), p).max() <= 1 + 1e-13 else (lo, mid)
    crit[str(p)] = lo
check("sector_not_excluded_by_basis_functions_for_p_above_1", min(crit.values()) > 0.05)
tn = {}
for m in (8, 64, 512, 4096):
    j = np.arange(m + 1)
    lb = gammaln(m + 1) - gammaln(j + 1) - gammaln(m - j + 1)
    b_ = 0.0
    for t in np.exp(np.linspace(-6, 2, 200)):
        r = math.exp(-t)
        pr = np.exp(lb + j * math.log((1 - r) / 2) + (m - j) * math.log((1 + r) / 2))
        b_ = max(b_, float((pr * np.abs(t * r * ((m - j) / (1 + r) - j / (1 - r)))).sum()))
    tn[m] = b_
check("derivative_tNP_t_unbounded_in_m_for_l_1_valued_functions", tn[4096] > 2 * tn[512] > 4 * tn[64])
meas["resolvent_and_holomorphy"] = {"l_1_resolvent_norm_at_minus_1_max_over_four_t": res_rows,
                                    "l_p_resolvent_uniform_upper_bound": lp_res,
                                    "lower_estimate_of_P_at_imaginary_time_m_40": im_rows,
                                    "largest_angle_not_excluded_by_basis_functions": crit,
                                    "l_1_norm_of_tNP_t_max_over_grid": tn, "hilbert_bound_of_tNP_t": math.exp(-1)}
section_done("defect")

# ---------------------------------------------------------------------------
# [7] First-order projection
# ---------------------------------------------------------------------------
say("[7] first-order projection")


def mean_abs_sum(m):
    return Fr(m * math.comb(m - 1, (m - 1) // 2), 2 ** (m - 1))


ok_ms = ok_mom = True
for m in range(1, 61):
    pm = [(abs(m - 2 * j), math.comb(m, j)) for j in range(m + 1)]
    ok_ms &= Fr(sum(a * c for a, c in pm), 2 ** m) == mean_abs_sum(m)
    ok_mom &= sum(a * a * c for a, c in pm) == m * 2 ** m and sum(a ** 4 * c for a, c in pm) == (3 * m * m - 2 * m) * 2 ** m
check("mean_absolute_sign_sum_closed_form_exact", ok_ms)
check("second_and_fourth_moments_exact", ok_mom)
check("polynomial_inequality_behind_the_lower_bound_exact",
      pmul([0, 1], pmul(pmul([-1, 1], [-1, 1]), [2, 1])) == [0, 2, -3, 0, 1])
check("sqrt_m_over_3_lower_and_sqrt_m_upper_bound_exact",
      all(Fr(m, 3) <= mean_abs_sum(m) ** 2 <= m for m in range(1, 1501)))
rad_l1 = {m: float(mean_abs_sum(m)) for m in (1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 64, 1024)}

eps_of = lambda m: np.array([[1.0 - 2 * ((i >> j) & 1) for j in range(m)] for i in range(2 ** m)])
ok_odd = True
for m in range(1, 9):
    n = 2 ** m
    Ei = np.array([[1 - 2 * ((i >> j) & 1) for j in range(m)] for i in range(n)], dtype=np.int64)
    f = np.zeros((n, n // 2), dtype=np.int64)
    for i in range(n):
        f[i, min(i, n - 1 - i)] = Ei[i, 0]
    g = Ei @ (Ei.T @ f)
    ok_odd &= all(Fr(int(x), n) == mean_abs_sum(m) for x in np.abs(g).sum(1))
check("l_1_value_of_first_order_projection_attained_for_dimension_2_to_the_m_minus_1_exact", ok_odd)

da, rad_tab, ok_r, short = 0.0, {}, True, 0.0
for m in range(1, 9):
    n, Ep = 2 ** m, eps_of(m)
    app = lambda f: Ep @ (Ep.T @ f) / n
    da = max(da, abs(mixed_norm(app(np.eye(n)), 1) - rad_l1[m]))
    for p in PS:
        est = {}
        for d in (2, 4, n):
            b_ = 0.0
            starts = [rng.standard_normal((n, d)), np.sign(rng.standard_normal((n, d)))]
            if d == n:
                starts += [np.eye(n), np.eye(n) + 0.1 * rng.standard_normal((n, n)), np.exp(0.7 * Ep @ Ep.T)]
            else:
                starts += [np.eye(d)[np.arange(n) % d]]
            for s_ in starts:
                b_ = max(b_, power_estimate(app, s_, p, 15 if m == 8 else 30))
            est[d] = b_
            ub = min(rad_l1[m] ** (2 / p - 1), 1 / math.sqrt(p - 1) if p > 1 else math.inf, d ** (1 / p - 0.5))
            ok_r &= b_ <= ub * (1 + 1e-10)
        rad_tab[f"m={m},p={p}"] = {"lower_estimate_by_n": {("2^m" if d == n and d > 4 else str(d)): x for d, x in est.items()},
                                   "upper_bound_interpolation": rad_l1[m] ** (2 / p - 1),
                                   "uniform_upper_bound": 1 / math.sqrt(p - 1) if p > 1 else None}
        if p == 1:
            short = max(short, 1 - est[n] / rad_l1[m])
        if p == 2:
            ok_r &= abs(est[n] - 1) < 1e-9
check("l_1_valued_first_order_projection_attained_on_basis_function", da < 1e-12)
check("first_order_projection_lower_estimates_below_proved_upper_bounds", ok_r)
check("power_iteration_recovers_l_1_value_of_first_order_projection", short < 1e-9)

rad_big, ok_rb = {}, True
for m in (4, 8, 12, 14):
    Ep = eps_of(m); n = 2 ** m
    S = Ep.sum(1)
    app = lambda f: (Ep @ (Ep.T @ f.T) / n).T
    for p in (1.25, 1.5):
        b_ = 0.0
        for g in (np.eye(1, n)[0], np.exp(0.5 * S), np.exp(1.5 * S / math.sqrt(m)), S, np.sign(S) + 0.01 * rng.standard_normal(n),
                  Ep[:, 0] + 0.2 * Ep[:, 1 % m], rng.standard_normal(n)):
            b_ = max(b_, power_estimate(app, g[None, :], p, 60))
        rad_big[f"m={m},p={p}"] = b_
        ok_rb &= b_ <= 1 / math.sqrt(p - 1) * (1 + 1e-12)
check("scalar_l_p_estimates_below_uniform_bound_up_to_m_14", ok_rb)

ok_kb, kb_non, kb_min = True, 0, math.inf
for trial in range(240):
    m = 1 + trial % 4
    n, Ep, p = 2 ** m, eps_of(m), (1, 1.05, 1.2, np.inf)[(trial // 4) % 4]
    if np.isinf(p):
        X = signs(n).T[:, :2 ** (n - 1)] if n <= 8 else signs(4).T[np.arange(n) % 4]
        X = X + 10.0 ** rng.uniform(-4, -1) * rng.standard_normal(X.shape)
    else:
        X = np.eye(n) + 10.0 ** rng.uniform(-5, -1.5) * rng.standard_normal((n, n))
    X = X / np.linalg.norm(X, p, axis=1).max()
    if n <= 8:
        sg = signs(n)
    else:
        bits = (np.arange(2 ** n)[:, None] >> np.arange(n)[None, :]) & 1
        sg = 1.0 - 2 * bits
    mn = min(np.linalg.norm(sg[i:i + 8192] @ X, p, axis=1).min() for i in range(0, len(sg), 8192))
    eta = 1 - mn / n
    R = np.linalg.norm(Ep @ (Ep.T @ X) / n, p, axis=1).min()
    low = float(mean_abs_sum(m)) - eta * m
    ok_kb &= R >= low - 1e-10
    kb_non += low > 0
    kb_min = min(kb_min, R - low)
check("first_order_projection_lower_bound_from_failure_of_B_convexity", ok_kb and kb_non >= 60)
cons = {}
ok_cons = True
for p in (1.1, 1.25, 1.5, 2.0):
    K2 = 1 / (p - 1)
    m = int(math.floor(12 * K2)) + 1
    eta_true, eta_pred = 1 - 2.0 ** (m * (1 / p - 1)), 1 / (2 * math.sqrt(3 * m))
    ok_cons &= eta_true >= eta_pred
    cons[str(p)] = {"m": m, "eta_of_l_p": eta_true, "eta_from_projection_bound": eta_pred}
check("B_convexity_constants_from_projection_bound_consistent_for_l_p", ok_cons)
ratio = {m: float(mean_abs_sum(m)) / math.sqrt(m) for m in (8, 64, 1024)}
meas["first_order_projection"] = {"l_1_exact_norm_n_2^m": rad_l1, "l_1_exact_norm_over_sqrt_m": ratio,
                                  "limit_sqrt_2_over_pi": math.sqrt(2 / math.pi),
                                  "l_p_valued": rad_tab, "scalar_l_p_lower_estimates": rad_big,
                                  "failure_of_B_convexity_cases_with_positive_lower_bound": kb_non,
                                  "constants_for_l_p": cons}
section_done("first_order_projection")

one_sided.update({
    "lower_estimates": [
        "defect.l_p_valued.lower_estimate (maximum over tested functions and three values of t)",
        "first_order_projection.l_p_valued.lower_estimate_by_n",
        "first_order_projection.scalar_l_p_lower_estimates",
        "defect.l_1_maximum_over_t (exact norm for each t, up to rounding; grid maximum over t, so a lower estimate of the supremum over t)",
        "resolvent_and_holomorphy: l_1 resolvent and tNP_t (exact norm for each t, maximum over tested t)",
        "resolvent_and_holomorphy.lower_estimate_of_P_at_imaginary_time_m_40",
        "global_supremum_lower_estimates (explicit times; values above 1e6 are cut off)"
    ],
    "upper_estimates": [
        "uniform_upper_bound 2^(N(2/p-1)) for the defect and 1/sqrt(p-1) for the first-order projection (proved, not sharp)",
        "upper_bound_interpolation",
        "l_p_resolvent_uniform_upper_bound",
        "largest_angle_not_excluded_by_basis_functions (an upper estimate, on a grid, for the angle of uniform boundedness)"
    ],
    "sampled_hypotheses": [
        "first times at which a norm reaches a level are found on a grid of 400 points and refined by bisection"
    ],
    "exact": [
        "l_1_exact_rational_values",
        "l_1_exact_norm_n_2^m",
        "commuting_projections.exact_cases"
    ]
})

wall = time.perf_counter() - T_START
timings["total"] = wall
passed = sum(checks.values())
results = {
    "parameters": {"seed": SEED, "threads": 1, "numpy": np.__version__, "scipy": scipy.__version__},
    "correctness_checks": checks,
    "one_sided_estimates": one_sided,
    "measurements": meas,
    "timings_s": timings,
    "summary": {
        "checks_passed": passed,
        "checks_total": len(checks),
        "all_checks_passed": passed == len(checks)
    }
}


def plain(x):
    if isinstance(x, dict):
        return {str(k): plain(y) for k, y in x.items()}
    if isinstance(x, (list, tuple)):
        return [plain(y) for y in x]
    if isinstance(x, np.generic):
        return x.item()
    return x


out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cosine_and_pisier_verification.json")
with open(out, "w") as fh:
    json.dump(plain(results), fh, indent=2, allow_nan=False)
    fh.write("\n")
for name, val in checks.items():
    say(f"  {'ok ' if val else 'NOT'}  {name}")
say(f"checks {passed}/{len(checks)}; wall time {wall:.1f}s")
sys.exit(0 if passed == len(checks) else 1)
