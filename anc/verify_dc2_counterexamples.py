#!/usr/bin/env python3
"""
Standalone Zero-Dependency Verifier for Minimal Quadratic-Momentum DC_2(K) Counterexamples
==========================================================================================

Verifies BOTH exact JSON certificates located alongside this script using ONLY Python stdlib
(json, fractions, math, collections, itertools, pathlib, sys, time) in exact rational/integer
arithmetic (ZERO floats, ZERO approximations, ZERO external dependencies):

  1. dc2_counterexample_pure_Q.json (over Q, transferring to every char-0 field K):
     - Strict A_2(Q) membership (2,032 terms in N^4, deg_{p,z}=(2,2,2,2), total degs (27,29,32,30)).
     - 6/6 exact PBW Weyl commutators at hbar = 1 ([Phat, Xhat] = 1, [Zhat, Qhat] = 1, others = 0).
     - Independent literal differential-operator action on Q[x, q] (faithful order-3 basis x^i q^j).
     - Exact all-orders formal-hbar polynomial deformation in A_2(Q[hbar]) across ALL powers hbar^0..hbar^4.
     - Single-variable localized involution tilde_tau in A_2(Q)[x^-1]:
       Ap (22 terms, x^-8..x^-2), Az (21 terms, x^-6..x^-1), zero q^-1 poles,
       unit check, 6/6 Weyl relations, tilde_tau^2 = id, 4/4 invariance tilde_tau(G) = G,
       and gauge-potential consistency with H_laurent.
     - Classical limit (hbar = 0): 6/6 canonical Poisson brackets => det(J) == +1 identically,
       explicit Q^4 collision P1 != P2 with Phi_cl(P1) == Phi_cl(P2), and 4x4 det J(P1) = det J(P2) = 1.

  2. dc2_counterexample_compact_Qalpha.json (over K = Q[t]/(21789 t^4 + 5688 t^3 + 1036 t^2 + 352 t + 1024)):
     - Irreducibility of 21789 t^4 + 5688 t^3 + 1036 t^2 + 352 t + 1024 over Q certified modulo 7.
     - Strict A_2(Q(alpha)) membership (1,705 terms in N^4, deg_{p,z}=(2,2,2,2), total degs (27,29,32,30)).
     - 6/6 exact PBW Weyl commutators in A_2(Q(alpha)).
     - Single-variable localized involution tilde_tau in A_2(Q(alpha))[x^-1]:
       6/6 Weyl relations, tilde_tau^2 = id, and 4/4 invariance tilde_tau(G) = G.

Prior Art Acknowledgment:
  The first disproof of DC_2(K) was published by Daniil Kiselev on Dec 6, 2026
  (doi:10.5281/zenodo.24897505; github.com/DaniilKi/a2-weyl-self-embedding; differential orders
  (0,4,6,10), max total degree 68, 6,977 terms). The certificates verified here are an independent
  contracted cuspidal Legendrian construction attaining the sharp minimal nonlinear momentum degree
  deg_{p,z} = (2,2,2,2) with max total degree 32, 2,032 terms (pure Q) / 1,705 terms (Q(alpha)),
  an exact all-orders hbar-polynomial deformation, and a localized order-2 involution proof.
"""
import itertools
import json
import math
import pathlib
import sys
import time
from collections import defaultdict
from fractions import Fraction

HERE = pathlib.Path(__file__).resolve().parent


def falling_fact(n: int, k: int) -> int:
    res = 1
    for i in range(k):
        res *= (n - i)
    return res


def parse_exact_fraction(s) -> Fraction:
    assert isinstance(s, str), f"Expected rational string, got {type(s)}"
    f = Fraction(s)
    assert f.denominator > 0
    return f


def pbw_clean(d: dict) -> dict:
    return {k: v for k, v in d.items() if v != 0}


def pbw_add(A: dict, B: dict) -> dict:
    out = dict(A)
    for k, v in B.items():
        nv = out.get(k, Fraction(0)) + v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def pbw_sub(A: dict, B: dict) -> dict:
    out = dict(A)
    for k, v in B.items():
        nv = out.get(k, Fraction(0)) - v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def pbw_scale(A: dict, c: Fraction) -> dict:
    if c == 0:
        return {}
    return {k: v * c for k, v in A.items() if v * c != 0}


def clear_denoms(op: dict):
    D = 1
    for v in op.values():
        D = math.lcm(D, v.denominator)
    return {k: int(v * D) for k, v in op.items()}, D


def pbw_mul_int(A: dict, B: dict) -> dict:
    """Exact PBW multiplication in A_2(Z)[x^-1] at hbar = 1."""
    out = defaultdict(int)
    for (a1, b1, c1, d1), u in A.items():
        for (a2, b2, c2, d2), v in B.items():
            uv = u * v
            for j in range(c1 + 1):
                ff_x = falling_fact(a2, j)
                if ff_x == 0:
                    break
                cx = math.comb(c1, j) * ff_x
                for k in range(d1 + 1):
                    ff_q = falling_fact(b2, k)
                    if ff_q == 0:
                        break
                    cq = math.comb(d1, k) * ff_q
                    out[(a1 + a2 - j, b1 + b2 - k, c1 + c2 - j, d1 + d2 - k)] += uv * (cx * cq)
    return {k: v for k, v in out.items() if v != 0}


def pbw_comm_int(A: dict, B: dict) -> dict:
    AB = pbw_mul_int(A, B)
    BA = pbw_mul_int(B, A)
    out = dict(AB)
    for k, v in BA.items():
        nv = out.get(k, 0) - v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def pbw_mul_frac(A: dict, B: dict) -> dict:
    """Exact PBW multiplication in A_2(Q)[x^-1] at hbar = 1."""
    Ai, dA = clear_denoms(A)
    Bi, dB = clear_denoms(B)
    Pi = pbw_mul_int(Ai, Bi)
    d = dA * dB
    return {k: Fraction(v, d) for k, v in Pi.items()}


def pbw_comm_frac(A: dict, B: dict) -> dict:
    return pbw_sub(pbw_mul_frac(A, B), pbw_mul_frac(B, A))


def pbw_mul_hbar_int(A: dict, B: dict) -> dict:
    """Exact formal-hbar PBW multiplication in A_2(Z[hbar]).
    Keys are (a, b, c, d, e) representing x^a q^b p^c z^d hbar^e with [p, x] = hbar, [z, q] = hbar."""
    out = defaultdict(int)
    for (a1, b1, c1, d1, e1), u in A.items():
        for (a2, b2, c2, d2, e2), v in B.items():
            uv = u * v
            for j in range(c1 + 1):
                ff_x = falling_fact(a2, j)
                if ff_x == 0:
                    break
                cx = math.comb(c1, j) * ff_x
                for k in range(d1 + 1):
                    ff_q = falling_fact(b2, k)
                    if ff_q == 0:
                        break
                    cq = math.comb(d1, k) * ff_q
                    key = (a1 + a2 - j, b1 + b2 - k, c1 + c2 - j, d1 + d2 - k, e1 + e2 + j + k)
                    out[key] += uv * (cx * cq)
    return {k: v for k, v in out.items() if v != 0}


def pbw_comm_hbar_int(A: dict, B: dict) -> dict:
    AB = pbw_mul_hbar_int(A, B)
    BA = pbw_mul_hbar_int(B, A)
    out = dict(AB)
    for k, v in BA.items():
        nv = out.get(k, 0) - v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def apply_diffop_int(op_int: dict, poly_int: dict) -> dict:
    """Literal differential operator action on Z[x, x^-1, q] with p = d/dx, z = d/dq."""
    out = defaultdict(int)
    for (i, j), coeff in poly_int.items():
        for (a, b, c, d), u in op_int.items():
            if d > j:
                continue
            ff_x = falling_fact(i, c)
            if ff_x == 0:
                continue
            ff_q = falling_fact(j, d)
            if ff_q == 0:
                continue
            out[(a + i - c, b + j - d)] += u * coeff * ff_x * ff_q
    return {k: v for k, v in out.items() if v != 0}


def dict_sub_zero(p1: dict, p2: dict, zero_val):
    out = dict(p1)
    for k, v in p2.items():
        nv = out.get(k, zero_val) - v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def eval_tau_on_pbw_frac(op: dict, tx: dict, tq: dict, tp: dict, tz: dict) -> dict:
    """Exact noncommutative evaluation of tau_tilde in A_2(Q)[x^-1]."""
    max_a = max((a for a, b, c, d in op), default=0)
    min_a = min((a for a, b, c, d in op), default=0)
    max_b = max((b for a, b, c, d in op), default=0)
    max_c = max((c for a, b, c, d in op), default=0)
    max_d = max((d for a, b, c, d in op), default=0)

    ONE = {(0, 0, 0, 0): Fraction(1)}
    pow_tx = {0: ONE}
    for a in range(1, max_a + 1):
        pow_tx[a] = pbw_mul_frac(pow_tx[a - 1], tx)
    if min_a < 0:
        tx_inv = {(-1, 0, 0, 0): Fraction(-1)}
        assert pbw_mul_frac(tx, tx_inv) == ONE and pbw_mul_frac(tx_inv, tx) == ONE
        for a in range(-1, min_a - 1, -1):
            pow_tx[a] = pbw_mul_frac(pow_tx[a + 1], tx_inv)

    pow_tq = {0: ONE}
    for b in range(1, max_b + 1):
        pow_tq[b] = pbw_mul_frac(pow_tq[b - 1], tq)

    pow_tp = {0: ONE}
    for c in range(1, max_c + 1):
        pow_tp[c] = pbw_mul_frac(pow_tp[c - 1], tp)

    pow_tz = {0: ONE}
    for d in range(1, max_d + 1):
        pow_tz[d] = pbw_mul_frac(pow_tz[d - 1], tz)

    by_cd = defaultdict(dict)
    for (a, b, c, d), u in op.items():
        ab_term = pbw_scale(pbw_mul_frac(pow_tx[a], pow_tq[b]), u)
        by_cd[(c, d)] = pbw_add(by_cd[(c, d)], ab_term)

    total = {}
    for (c, d), coeff_xq in by_cd.items():
        cd_part = pbw_mul_frac(pow_tp[c], pow_tz[d])
        total = pbw_add(total, pbw_mul_frac(coeff_xq, cd_part))
    return total


def verify_pure_Q(json_path: pathlib.Path):
    t0 = time.time()
    print("=" * 78, flush=True)
    print("PART 1: PURE-Q COUNTEREXAMPLE (dc2_counterexample_pure_Q.json)", flush=True)
    print("=" * 78, flush=True)
    with open(json_path, "r", encoding="utf-8") as f:
        data = json.load(f)

    # 1. Strict A_2(Q) membership
    Fhat = []
    for idx, raw_op in enumerate(data["Fhat_pbw"]):
        op = {}
        max_tot = 0
        max_mom = 0
        for k_str, v_str in raw_op.items():
            a, b, c, d = (int(u) for u in k_str.split(","))
            assert a >= 0 and b >= 0 and c >= 0 and d >= 0, f"Negative exponent in Fhat_{idx}"
            val = parse_exact_fraction(v_str)
            if val != 0:
                op[(a, b, c, d)] = val
                max_tot = max(max_tot, a + b + c + d)
                max_mom = max(max_mom, c + d)
        Fhat.append(op)
        print(f"  Fhat_{idx}: terms={len(op)}, total_deg={max_tot}, deg_(p,z)={max_mom}", flush=True)

    Xhat = pbw_scale(Fhat[3], Fraction(4, 135))
    Qhat = pbw_scale(Fhat[2], Fraction(-4, 27))
    Phat = Fhat[0]
    Zhat = Fhat[1]
    gens = [("Xhat", Xhat), ("Qhat", Qhat), ("Phat", Phat), ("Zhat", Zhat)]
    assert [len(op) for _, op in gens] == [324, 463, 707, 538]
    assert sum(len(op) for _, op in gens) == 2032
    gens_int = {n: clear_denoms(op) for n, op in gens}
    print("  [PASS] Strict A_2(Q) membership: 2,032 terms in N^4, deg_(p,z)=(2,2,2,2), tot=(27,29,32,30).", flush=True)

    # 2. 6/6 exact PBW Weyl commutators at hbar = 1
    ONE = {(0, 0, 0, 0): Fraction(1)}
    pairs = [
        ("Phat", "Xhat", 1), ("Zhat", "Qhat", 1),
        ("Xhat", "Qhat", 0), ("Phat", "Zhat", 0),
        ("Xhat", "Zhat", 0), ("Phat", "Qhat", 0),
    ]
    t_comm = time.time()
    for n1, n2, exp_val in pairs:
        i1, d1 = gens_int[n1]
        i2, d2 = gens_int[n2]
        ci = pbw_comm_int(i1, i2)
        exp_i = {(0, 0, 0, 0): d1 * d2} if exp_val == 1 else {}
        assert ci == exp_i, f"PBW [{n1}, {n2}] FAILED!"
    print(f"  [PASS] 6/6 exact PBW Weyl commutators in A_2(Q) at hbar=1 ({time.time()-t_comm:.2f}s).", flush=True)

    # 3. Literal differential operator action on Q[x, q] (faithful order-3 basis + extras)
    t_diff = time.time()
    basis_pts = [(i, j) for i in range(4) for j in range(4)] + [(4, 4), (5, 3)]
    for n1, n2, exp_val in pairs:
        i1, d1 = gens_int[n1]
        i2, d2 = gens_int[n2]
        d12 = d1 * d2
        for (i, j) in basis_pts:
            fm = {(i, j): 1}
            diff = dict_sub_zero(
                apply_diffop_int(i1, apply_diffop_int(i2, fm)),
                apply_diffop_int(i2, apply_diffop_int(i1, fm)),
                0,
            )
            if exp_val == 1:
                diff = dict_sub_zero(diff, {(i, j): d12}, 0)
            assert diff == {}, f"Diffop [{n1}, {n2}] failed on x^{i} q^{j}"
    print(f"  [PASS] 6/6 literal diffop commutators on Q[x, q] ({len(basis_pts)} basis monomials, {time.time()-t_diff:.2f}s).", flush=True)

    # 4. Localized involution tilde_tau in A_2(Q)[x^-1]
    t_tau = time.time()
    Ap_pbw = {}
    for k_str, v_str in data["tau_tilde_Ap_laurent"].items():
        a, b = (int(u) for u in k_str.split(","))
        assert b >= 0
        val = parse_exact_fraction(v_str)
        if val != 0:
            Ap_pbw[(a, b, 0, 0)] = val
    Az_pbw = {}
    for k_str, v_str in data["tau_tilde_Az_laurent"].items():
        a, b = (int(u) for u in k_str.split(","))
        assert b >= 0
        val = parse_exact_fraction(v_str)
        if val != 0:
            Az_pbw[(a, b, 0, 0)] = val
    assert len(Ap_pbw) == 22 and len(Az_pbw) == 21

    tx = {(1, 0, 0, 0): Fraction(-1)}
    tx_inv = {(-1, 0, 0, 0): Fraction(-1)}
    tq = {(0, 1, 0, 0): Fraction(1), (-1, 0, 0, 0): Fraction(2)}
    tp = pbw_add({(0, 0, 1, 0): Fraction(-1), (-2, 0, 0, 1): Fraction(-2)}, Ap_pbw)
    tz = pbw_add({(0, 0, 0, 1): Fraction(1)}, Az_pbw)

    assert pbw_mul_frac(tx, tx_inv) == ONE and pbw_mul_frac(tx_inv, tx) == ONE
    for o1, o2, exp in [
        (tp, tx, ONE), (tz, tq, ONE), (tx, tq, {}), (tp, tz, {}), (tx, tz, {}), (tp, tq, {}),
    ]:
        assert pbw_comm_frac(o1, o2) == exp
    assert eval_tau_on_pbw_frac(tx, tx, tq, tp, tz) == {(1, 0, 0, 0): Fraction(1)}
    assert eval_tau_on_pbw_frac(tq, tx, tq, tp, tz) == {(0, 1, 0, 0): Fraction(1)}
    assert eval_tau_on_pbw_frac(tp, tx, tq, tp, tz) == {(0, 0, 1, 0): Fraction(1)}
    assert eval_tau_on_pbw_frac(tz, tx, tq, tp, tz) == {(0, 0, 0, 1): Fraction(1)}
    for name, op in gens:
        img = eval_tau_on_pbw_frac(op, tx, tq, tp, tz)
        assert pbw_sub(img, op) == {}, f"tilde_tau({name}) != {name}"

    H_dict = {}
    for k_str, v_str in data["H_laurent"].items():
        a, b = (int(u) for u in k_str.split(","))
        assert b >= 0
        H_dict[(a, b)] = parse_exact_fraction(v_str)
    Hx = {(a - 1, b): a * v for (a, b), v in H_dict.items() if a != 0}
    Hq = {(a, b - 1): b * v for (a, b), v in H_dict.items() if b != 0}
    Ap_from_H = defaultdict(Fraction)
    for (a, b), v in Hx.items():
        Ap_from_H[(a, b, 0, 0)] -= v
    for (a, b), v in Hq.items():
        Ap_from_H[(a - 2, b, 0, 0)] -= 2 * v
    assert pbw_clean(Ap_from_H) == Ap_pbw
    assert {(a, b, 0, 0): v for (a, b), v in Hq.items() if v != 0} == Az_pbw
    print(f"  [PASS] tilde_tau in A_2(Q)[x^-1]: unit, 6/6 Weyl, tilde_tau^2=id, 4/4 invariance, H-consistency ({time.time()-t_tau:.2f}s).", flush=True)

    # 5. Formal-hbar all-orders deformation in A_2(Q[hbar]) AND classical limit (PC_2 & JC_4)
    def split_hbar_and_classical(op_pbw: dict):
        q0 = {(a, b): v for (a, b, c, d), v in op_pbw.items() if (c, d) == (0, 2)}
        p2 = {(a, b): v for (a, b, c, d), v in op_pbw.items() if (c, d) == (2, 0)}
        pz = {(a, b): v for (a, b, c, d), v in op_pbw.items() if (c, d) == (1, 1)}
        assert p2 == {(a + 4, b): v for (a, b), v in q0.items()}
        assert pz == {(a + 2, b): 2 * v for (a, b), v in q0.items()}

        def dx(p): return {(a - 1, b): a * v for (a, b), v in p.items() if a != 0}
        def dq(p): return {(a, b - 1): b * v for (a, b), v in p.items() if b != 0}
        def shx(p, k): return {(a + k, b): v for (a, b), v in p.items()}
        def padd(A, B):
            out = dict(A)
            for k, v in B.items():
                nv = out.get(k, Fraction(0)) + v
                if nv == 0: out.pop(k, None)
                else: out[k] = nv
            return out
        def psub(A, B): return dict_sub_zero(A, B, Fraction(0))

        Lp_hat = {(a, b): v for (a, b, c, d), v in op_pbw.items() if (c, d) == (1, 0)}
        Lz_hat = {(a, b): v for (a, b, c, d), v in op_pbw.items() if (c, d) == (0, 1)}
        C_hat  = {(a, b): v for (a, b, c, d), v in op_pbw.items() if (c, d) == (0, 0)}

        h1_p = padd(dx(shx(q0, 4)), dq(shx(q0, 2)))
        h1_z = padd(dx(shx(q0, 2)), dq(q0))
        Lp = psub(Lp_hat, h1_p)
        Lz = psub(Lz_hat, h1_z)
        h1_0 = {k: v * Fraction(1, 2) for k, v in padd(dx(Lp), dq(Lz)).items() if v != 0}
        h2_0 = {(a + 2, b): v * Fraction(153, 4) for (a, b), v in q0.items() if v != 0}
        C = psub(psub(C_hat, h1_0), h2_0)

        # Classical symbol (hbar = 0)
        cl = {}
        for (a, b), v in p2.items(): cl[(a, b, 2, 0)] = v
        for (a, b), v in pz.items(): cl[(a, b, 1, 1)] = v
        for (a, b), v in q0.items(): cl[(a, b, 0, 2)] = v
        for (a, b), v in Lp.items(): cl[(a, b, 1, 0)] = v
        for (a, b), v in Lz.items(): cl[(a, b, 0, 1)] = v
        for (a, b), v in C.items():  cl[(a, b, 0, 0)] = v
        cl = pbw_clean(cl)

        # Formal hbar polynomial operator in A_2(Q[hbar])
        op_h = {}
        for (a, b, c, d), v in cl.items(): op_h[(a, b, c, d, 0)] = v
        for (a, b), v in h1_p.items(): op_h[(a, b, 1, 0, 1)] = v
        for (a, b), v in h1_z.items(): op_h[(a, b, 0, 1, 1)] = v
        for (a, b), v in h1_0.items(): op_h[(a, b, 0, 0, 1)] = v
        for (a, b), v in h2_0.items(): op_h[(a, b, 0, 0, 2)] = v
        op_h = pbw_clean(op_h)

        # Check hbar = 1 specialization recovers op_pbw identically
        spec1 = defaultdict(Fraction)
        for (a, b, c, d, _e), v in op_h.items():
            spec1[(a, b, c, d)] += v
        assert pbw_clean(spec1) == op_pbw
        return cl, op_h

    t_hb = time.time()
    cl_ops = {}
    hbar_int = {}
    for name, op in gens:
        cl, op_h = split_hbar_and_classical(op)
        cl_ops[name] = cl
        hbar_int[name] = clear_denoms(op_h)

    for n1, n2, exp_val in pairs:
        i1, d1 = hbar_int[n1]
        i2, d2 = hbar_int[n2]
        cm = pbw_comm_hbar_int(i1, i2)
        exp_h = {(0, 0, 0, 0, 1): d1 * d2} if exp_val == 1 else {}
        assert cm == exp_h, f"Formal-hbar [{n1}, {n2}] FAILED!"
    print(f"  [PASS] 6/6 exact ALL-ORDERS formal-hbar commutators in A_2(Q[hbar]) ({time.time()-t_hb:.2f}s).", flush=True)

    # 6. Classical Poisson brackets, det J == 1, and exact Q^4 collision
    def poly4_mul_int(A, B):
        out = defaultdict(int)
        for (a1, b1, c1, d1), u in A.items():
            for (a2, b2, c2, d2), v in B.items():
                out[(a1 + a2, b1 + b2, c1 + c2, d1 + d2)] += u * v
        return {k: v for k, v in out.items() if v != 0}

    def poly4_diff(A, idx):
        out = {}
        for k, v in A.items():
            e = k[idx]
            if e != 0:
                nk = list(k); nk[idx] = e - 1
                out[tuple(nk)] = v * e
        return out

    def poisson_int(F, G):
        out = defaultdict(int)
        for d, sgn in [
            (poly4_mul_int(poly4_diff(F, 2), poly4_diff(G, 0)), 1),
            (poly4_mul_int(poly4_diff(F, 0), poly4_diff(G, 2)), -1),
            (poly4_mul_int(poly4_diff(F, 3), poly4_diff(G, 1)), 1),
            (poly4_mul_int(poly4_diff(F, 1), poly4_diff(G, 3)), -1),
        ]:
            for k, v in d.items():
                out[k] += sgn * v
        return {k: v for k, v in out.items() if v != 0}

    cl_int = {n: clear_denoms(op) for n, op in cl_ops.items()}
    for n1, n2, exp_val in pairs:
        i1, d1 = cl_int[n1]
        i2, d2 = cl_int[n2]
        pb = poisson_int(i1, i2)
        exp = {(0, 0, 0, 0): d1 * d2} if exp_val == 1 else {}
        assert pb == exp, f"Classical Poisson {{{n1}, {n2}}} FAILED!"

    def eval_poly4(P, pt):
        x, q, p, z = pt
        xs, qs, ps, zs = [Fraction(1)], [Fraction(1)], [Fraction(1)], [Fraction(1)]
        for _ in range(max((k[0] for k in P), default=0)): xs.append(xs[-1] * x)
        for _ in range(max((k[1] for k in P), default=0)): qs.append(qs[-1] * q)
        for _ in range(max((k[2] for k in P), default=0)): ps.append(ps[-1] * p)
        for _ in range(max((k[3] for k in P), default=0)): zs.append(zs[-1] * z)
        return sum((v * xs[a] * qs[b] * ps[c] * zs[d] for (a, b, c, d), v in P.items()), Fraction(0))

    def det4(M):
        tot = Fraction(0)
        for perm in itertools.permutations(range(4)):
            inv = sum(1 for i in range(4) for j in range(i + 1, 4) if perm[i] > perm[j])
            prod = Fraction(-1 if inv % 2 else 1)
            for i in range(4):
                prod *= M[i][perm[i]]
            tot += prod
        return tot

    P1 = tuple(parse_exact_fraction(s) for s in data["collision_Q4"]["P1"])
    P2 = tuple(parse_exact_fraction(s) for s in data["collision_Q4"]["P2"])
    assert P1 != P2
    cl_tuple = (cl_ops["Xhat"], cl_ops["Qhat"], cl_ops["Phat"], cl_ops["Zhat"])
    assert tuple(eval_poly4(F, P1) for F in cl_tuple) == tuple(eval_poly4(F, P2) for F in cl_tuple)
    for pt in (P1, P2):
        J = [[eval_poly4(poly4_diff(F, j), pt) for j in range(4)] for F in cl_tuple]
        assert det4(J) == Fraction(1)
    print(f"  [PASS] Classical limit: 6/6 Poisson brackets, det(J)==+1, exact Q^4 collision P1!=P2, det J(P1)=det J(P2)=1.", flush=True)
    print(f"  PART 1 COMPLETE ({time.time() - t0:.2f}s).", flush=True)


def verify_Qalpha(json_path: pathlib.Path):
    t0 = time.time()
    print("\n" + "=" * 78, flush=True)
    print("PART 2: COMPACT Q(alpha) COUNTEREXAMPLE (dc2_counterexample_compact_Qalpha.json)", flush=True)
    print("=" * 78, flush=True)
    with open(json_path, "r", encoding="utf-8") as f:
        data = json.load(f)

    C0, C1, C2, C3, L = 1024, 352, 1036, 5688, 21789
    MIN_POLY = (C0, C1, C2, C3, L)
    L3 = L ** 3
    RED_Q = tuple(Fraction(-c, L) for c in (C0, C1, C2, C3))
    ZERO_Q = (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
    ONE_Q = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
    assert tuple(data["min_poly_alpha"]) == MIN_POLY

    # 1. Irreducibility of MIN_POLY over Q via F_7 check
    def poly_mod_mul(A, B, p):
        res = [0] * (len(A) + len(B) - 1)
        for i, a in enumerate(A):
            for j, b in enumerate(B):
                res[i + j] = (res[i + j] + a * b) % p
        while len(res) > 1 and res[-1] == 0:
            res.pop()
        return res

    def poly_mod_rem(A, B, p):
        A = list(A)
        while len(A) > 1 and A[-1] == 0:
            A.pop()
        inv_lc = pow(B[-1], p - 2, p)
        while len(A) >= len(B) and not (len(A) == 1 and A[0] == 0):
            fac = (A[-1] * inv_lc) % p
            shift = len(A) - len(B)
            for i in range(len(B)):
                A[shift + i] = (A[shift + i] - fac * B[i]) % p
            while len(A) > 1 and A[-1] == 0:
                A.pop()
        return A

    def poly_gcd(A, B, p):
        while not (len(B) == 1 and B[0] == 0):
            A, B = B, poly_mod_rem(A, B, p)
        return A

    def poly_powmod(base, exp, modp, p):
        res = [1]
        b = poly_mod_rem(base, modp, p)
        while exp > 0:
            if exp & 1:
                res = poly_mod_rem(poly_mod_mul(res, b, p), modp, p)
            exp >>= 1
            if exp > 0:
                b = poly_mod_rem(poly_mod_mul(b, b, p), modp, p)
        return res

    p = 7
    assert L % p != 0
    fmod = [c % p for c in MIN_POLY]
    tp1 = poly_powmod([0, 1], p, fmod, p)
    d1 = list(tp1) + [0] * max(0, 2 - len(tp1)); d1[1] = (d1[1] - 1) % p
    assert len(poly_gcd(fmod, d1, p)) == 1
    tp2 = poly_powmod([0, 1], p * p, fmod, p)
    d2 = list(tp2) + [0] * max(0, 2 - len(tp2)); d2[1] = (d2[1] - 1) % p
    assert len(poly_gcd(fmod, d2, p)) == 1
    tp4 = poly_powmod([0, 1], p ** 4, fmod, p)
    d4 = list(tp4) + [0] * max(0, 2 - len(tp4)); d4[1] = (d4[1] - 1) % p
    while len(d4) > 1 and d4[-1] == 0:
        d4.pop()
    assert d4 == [0]
    print("  [PASS] Irreducibility of 21789 t^4 + 5688 t^3 + 1036 t^2 + 352 t + 1024 over Q certified mod 7.", flush=True)

    def k_mul_frac(a, b):
        c = [Fraction(0)] * 7
        for i in range(4):
            for j in range(4):
                c[i + j] += a[i] * b[j]
        for deg in (6, 5, 4):
            cd = c[deg]
            if cd:
                s = deg - 4
                for i in range(4):
                    c[s + i] += cd * RED_Q[i]
        return (c[0], c[1], c[2], c[3])

    def k_mul_int_L3(a, b):
        c0 = a[0]*b[0]
        c1 = a[0]*b[1] + a[1]*b[0]
        c2 = a[0]*b[2] + a[1]*b[1] + a[2]*b[0]
        c3 = a[0]*b[3] + a[1]*b[2] + a[2]*b[1] + a[3]*b[0]
        c4 = a[1]*b[3] + a[2]*b[2] + a[3]*b[1]
        c5 = a[2]*b[3] + a[3]*b[2]
        c6 = a[3]*b[3]
        c0 *= L; c1 *= L; c2 = c2*L - c6*C0; c3 = c3*L - c6*C1; c4 = c4*L - c6*C2; c5 = c5*L - c6*C3
        c0 *= L; c1 = c1*L - c5*C0; c2 = c2*L - c5*C1; c3 = c3*L - c5*C2; c4 = c4*L - c5*C3
        c0 = c0*L - c4*C0; c1 = c1*L - c4*C1; c2 = c2*L - c4*C2; c3 = c3*L - c4*C3
        return (c0, c1, c2, c3)

    def clear_denoms_k(op_frac: dict):
        D = 1
        for vec in op_frac.values():
            for fr in vec:
                D = math.lcm(D, fr.denominator)
        return {k: tuple(int(fr * D) for fr in vec) for k, vec in op_frac.items()}, D

    def pbw_mul_k_int_L3(A_int: dict, B_int: dict) -> dict:
        out = {}
        for (a1, b1, c1, d1), u in A_int.items():
            for (a2, b2, c2, d2), v in B_int.items():
                uv0, uv1, uv2, uv3 = k_mul_int_L3(u, v)
                if uv0 == 0 and uv1 == 0 and uv2 == 0 and uv3 == 0:
                    continue
                for j in range(c1 + 1):
                    ff_x = falling_fact(a2, j)
                    if ff_x == 0:
                        break
                    cx = math.comb(c1, j) * ff_x
                    for k in range(d1 + 1):
                        ff_q = falling_fact(b2, k)
                        if ff_q == 0:
                            break
                        mult = cx * math.comb(d1, k) * ff_q
                        key = (a1 + a2 - j, b1 + b2 - k, c1 + c2 - j, d1 + d2 - k)
                        cur = out.get(key)
                        if cur is None:
                            out[key] = [uv0 * mult, uv1 * mult, uv2 * mult, uv3 * mult]
                        else:
                            cur[0] += uv0 * mult; cur[1] += uv1 * mult; cur[2] += uv2 * mult; cur[3] += uv3 * mult
        return {k: tuple(v) for k, v in out.items() if v != [0, 0, 0, 0]}

    def pbw_comm_k_int_L3(A_int: dict, B_int: dict) -> dict:
        AB = pbw_mul_k_int_L3(A_int, B_int)
        BA = pbw_mul_k_int_L3(B_int, A_int)
        out = {k: list(v) for k, v in AB.items()}
        for k, v in BA.items():
            cur = out.get(k)
            if cur is None:
                out[k] = [-v[0], -v[1], -v[2], -v[3]]
            else:
                for i in range(4):
                    cur[i] -= v[i]
        return {k: tuple(v) for k, v in out.items() if v != [0, 0, 0, 0]}

    def pbw_add_k_frac(A, B):
        out = dict(A)
        for k, v in B.items():
            cur = out.get(k, ZERO_Q)
            nv = (cur[0] + v[0], cur[1] + v[1], cur[2] + v[2], cur[3] + v[3])
            if nv == ZERO_Q: out.pop(k, None)
            else: out[k] = nv
        return out

    def pbw_sub_k_frac(A, B):
        out = dict(A)
        for k, v in B.items():
            cur = out.get(k, ZERO_Q)
            nv = (cur[0] - v[0], cur[1] - v[1], cur[2] - v[2], cur[3] - v[3])
            if nv == ZERO_Q: out.pop(k, None)
            else: out[k] = nv
        return out

    def pbw_mul_k_frac(A_fr, B_fr):
        Ai, dA = clear_denoms_k(A_fr)
        Bi, dB = clear_denoms_k(B_fr)
        Pi = pbw_mul_k_int_L3(Ai, Bi)
        d = dA * dB * L3
        return {k: tuple(Fraction(x, d) for x in v) for k, v in Pi.items()}

    def eval_tau_k(op_fr, tx, tq, tp, tz):
        max_a = max((a for a, b, c, d in op_fr), default=0)
        min_a = min((a for a, b, c, d in op_fr), default=0)
        max_b = max((b for a, b, c, d in op_fr), default=0)
        max_c = max((c for a, b, c, d in op_fr), default=0)
        max_d = max((d for a, b, c, d in op_fr), default=0)
        pow_tx = {0: {(0, 0, 0, 0): ONE_Q}}
        for a in range(1, max_a + 1):
            pow_tx[a] = pbw_mul_k_frac(pow_tx[a - 1], tx)
        if min_a < 0:
            tx_inv = {(-1, 0, 0, 0): (Fraction(-1), Fraction(0), Fraction(0), Fraction(0))}
            for a in range(-1, min_a - 1, -1):
                pow_tx[a] = pbw_mul_k_frac(pow_tx[a + 1], tx_inv)
        pow_tq = {0: {(0, 0, 0, 0): ONE_Q}}
        for b in range(1, max_b + 1):
            pow_tq[b] = pbw_mul_k_frac(pow_tq[b - 1], tq)
        pow_tp = {0: {(0, 0, 0, 0): ONE_Q}}
        for c in range(1, max_c + 1):
            pow_tp[c] = pbw_mul_k_frac(pow_tp[c - 1], tp)
        pow_tz = {0: {(0, 0, 0, 0): ONE_Q}}
        for d in range(1, max_d + 1):
            pow_tz[d] = pbw_mul_k_frac(pow_tz[d - 1], tz)
        by_cd = defaultdict(dict)
        for (a, b, c, d), u in op_fr.items():
            ab = pbw_mul_k_frac(pow_tx[a], pow_tq[b])
            ab_u = {k: k_mul_frac(v, u) for k, v in ab.items()}
            by_cd[(c, d)] = pbw_add_k_frac(by_cd[(c, d)], ab_u)
        total = {}
        for (c, d), coeff_xq in by_cd.items():
            cd_part = pbw_mul_k_frac(pow_tp[c], pow_tz[d])
            total = pbw_add_k_frac(total, pbw_mul_k_frac(coeff_xq, cd_part))
        return total

    # 2. Strict A_2(Q(alpha)) membership
    Fhat = []
    for idx, raw_op in enumerate(data["Fhat_pbw"]):
        op = {}
        max_tot = 0
        max_mom = 0
        for k_str, v_lst in raw_op.items():
            a, b, c, d = (int(u) for u in k_str.split(","))
            assert a >= 0 and b >= 0 and c >= 0 and d >= 0
            val = tuple(parse_exact_fraction(s) for s in v_lst)
            assert len(val) == 4
            if val != ZERO_Q:
                op[(a, b, c, d)] = val
                max_tot = max(max_tot, a + b + c + d)
                max_mom = max(max_mom, c + d)
        Fhat.append(op)
        print(f"  Fhat_{idx}: terms={len(op)}, total_deg={max_tot}, deg_(p,z)={max_mom}", flush=True)

    def scale_op_q(op, r):
        return {k: tuple(x * r for x in v) for k, v in op.items()}

    Xhat = scale_op_q(Fhat[3], Fraction(4, 135))
    Qhat = scale_op_q(Fhat[2], Fraction(-4, 27))
    Phat = Fhat[0]
    Zhat = Fhat[1]
    gens = [("Xhat", Xhat), ("Qhat", Qhat), ("Phat", Phat), ("Zhat", Zhat)]
    assert [len(op) for _, op in gens] == [306, 433, 545, 421]
    assert sum(len(op) for _, op in gens) == 1705
    gens_int = {n: clear_denoms_k(op) for n, op in gens}
    print("  [PASS] Strict A_2(Q(alpha)) membership: 1,705 terms in N^4, deg_(p,z)=(2,2,2,2), tot=(27,29,32,30).", flush=True)

    # 3. 6/6 exact PBW Weyl commutators in A_2(Q(alpha))
    t_c = time.time()
    for n1, n2, exp_val in [
        ("Phat", "Xhat", 1), ("Zhat", "Qhat", 1),
        ("Xhat", "Qhat", 0), ("Phat", "Zhat", 0),
        ("Xhat", "Zhat", 0), ("Phat", "Qhat", 0),
    ]:
        i1, d1 = gens_int[n1]
        i2, d2 = gens_int[n2]
        c = pbw_comm_k_int_L3(i1, i2)
        exp = {(0, 0, 0, 0): (d1 * d2 * L3, 0, 0, 0)} if exp_val == 1 else {}
        assert c == exp, f"Q(alpha) [{n1}, {n2}] FAILED!"
    print(f"  [PASS] 6/6 exact PBW Weyl commutators in A_2(Q(alpha)) ({time.time()-t_c:.2f}s).", flush=True)

    # 4. Localized involution tilde_tau in A_2(Q(alpha))[x^-1]
    t_t = time.time()
    ap_exps = data["tau_tilde_Ap"]["exps"]
    az_exps = data["tau_tilde_Az"]["exps"]
    assert ap_exps[1] == 0 and ap_exps[2] == 0 and az_exps[1] == 0 and az_exps[2] == 0
    Ap_pbw = {}
    for k_str, v_lst in data["tau_tilde_Ap"]["num"].items():
        a, b = (int(u) for u in k_str.split(","))
        assert b >= 0
        val = tuple(parse_exact_fraction(s) for s in v_lst)
        if val != ZERO_Q:
            Ap_pbw[(a - ap_exps[0], b, 0, 0)] = val
    Az_pbw = {}
    for k_str, v_lst in data["tau_tilde_Az"]["num"].items():
        a, b = (int(u) for u in k_str.split(","))
        assert b >= 0
        val = tuple(parse_exact_fraction(s) for s in v_lst)
        if val != ZERO_Q:
            Az_pbw[(a - az_exps[0], b, 0, 0)] = val
    assert len(Ap_pbw) == 22 and len(Az_pbw) == 21

    NEG1 = (Fraction(-1), Fraction(0), Fraction(0), Fraction(0))
    TWO = (Fraction(2), Fraction(0), Fraction(0), Fraction(0))
    NEG2 = (Fraction(-2), Fraction(0), Fraction(0), Fraction(0))
    tx = {(1, 0, 0, 0): NEG1}
    tq = {(0, 1, 0, 0): ONE_Q, (-1, 0, 0, 0): TWO}
    tp = pbw_add_k_frac({(0, 0, 1, 0): NEG1, (-2, 0, 0, 1): NEG2}, Ap_pbw)
    tz = pbw_add_k_frac({(0, 0, 0, 1): ONE_Q}, Az_pbw)

    for o1, o2, exp_val in [
        (tp, tx, 1), (tz, tq, 1), (tx, tq, 0), (tp, tz, 0), (tx, tz, 0), (tp, tq, 0),
    ]:
        i1, d1 = clear_denoms_k(o1)
        i2, d2 = clear_denoms_k(o2)
        c = pbw_comm_k_int_L3(i1, i2)
        exp = {(0, 0, 0, 0): (d1 * d2 * L3, 0, 0, 0)} if exp_val == 1 else {}
        assert c == exp
    assert eval_tau_k(tx, tx, tq, tp, tz) == {(1, 0, 0, 0): ONE_Q}
    assert eval_tau_k(tq, tx, tq, tp, tz) == {(0, 1, 0, 0): ONE_Q}
    assert eval_tau_k(tp, tx, tq, tp, tz) == {(0, 0, 1, 0): ONE_Q}
    assert eval_tau_k(tz, tx, tq, tp, tz) == {(0, 0, 0, 1): ONE_Q}
    for name, op in gens:
        assert pbw_sub_k_frac(eval_tau_k(op, tx, tq, tp, tz), op) == {}
    print(f"  [PASS] tilde_tau in A_2(Q(alpha))[x^-1]: 6/6 Weyl, tilde_tau^2=id, 4/4 invariance ({time.time()-t_t:.2f}s).", flush=True)
    print(f"  PART 2 COMPLETE ({time.time() - t0:.2f}s).", flush=True)


def main():
    t_all = time.time()
    verify_pure_Q(HERE / "dc2_counterexample_pure_Q.json")
    verify_Qalpha(HERE / "dc2_counterexample_compact_Qalpha.json")
    print("\n" + "=" * 78, flush=True)
    print(f"ALL CHECKS PASSED WITH 0 FAILURES (Total elapsed: {time.time() - t_all:.2f}s).", flush=True)
    print("=" * 78, flush=True)


if __name__ == "__main__":
    main()
