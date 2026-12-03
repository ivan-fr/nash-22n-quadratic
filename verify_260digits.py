#!/usr/bin/env python3
"""
Independent exact symbolic (SymPy) + 260-digit arbitrary-precision (mpmath)
verifier for the 29-equilibrium 2 x 2 x 4 integer witness G29.

Verifies from first principles:
  1. All 29 equilibria satisfy exact Nash indifference (symbolic == 0, 260-digit res < 1e-250).
  2. Strict probability positivity on support and strict regret margin off support.
  3. Pairwise distinctness of all 29 strategy profiles.
  4. Exact support Jacobian determinant det(-J) != 0 and exact Shapley index sum == +1.
"""
import json
import sympy as sp
import mpmath as mp

mp.mp.dps = 260

D0 = [[24, -10, 3, -28], [-28, 30, -11, 34]]
D1 = [[-1, 2, 13, -39], [29, -1, -22, 2]]
U2 = [
    [[0, 17, 12, 20], [0, -38, -14, -32]],
    [[0, -5, 2, -16], [0, 10, -19, 29]],
]

def sp_bilin(m00, m10, m01, m11):
    return m00, m10 - m00, m01 - m00, m11 - m10 - m01 + m00

def sp_eval_d0(y, z):
    return sum(((1 - y) * D0[0][k] + y * D0[1][k]) * z[k] for k in range(4))

def sp_eval_d1(x, z):
    return sum(((1 - x) * D1[0][k] + x * D1[1][k]) * z[k] for k in range(4))

def sp_eval_u2(x, y, k):
    return ((1 - x) * (1 - y) * U2[0][0][k] + x * (1 - y) * U2[1][0][k]
            + (1 - x) * y * U2[0][1][k] + x * y * U2[1][1][k])

def support_neg_jac_det(x, y, z, s0, s1, s2):
    # Exact symbolic Jacobian of F(vars) = 0; returns det(-J).
    xs, ys = sp.Symbol("x"), sp.Symbol("y")
    zvars = [sp.Symbol(f"z{m}") for m in s2[1:]]
    z_expr = [sp.Integer(0)] * 4
    if len(s2) == 1:
        z_expr[s2[0]] = sp.Integer(1)
    else:
        for idx, m in enumerate(s2[1:]):
            z_expr[m] = zvars[idx]
        z_expr[s2[0]] = 1 - sum(zvars)

    x_expr = xs if len(s0) == 2 else sp.Integer(s0[0])
    y_expr = ys if len(s1) == 2 else sp.Integer(s1[0])

    vars_list = []
    eqs = []
    if len(s0) == 2:
        vars_list.append(xs)
        eqs.append(sp_eval_d0(y_expr, z_expr))
    if len(s1) == 2:
        vars_list.append(ys)
        eqs.append(sp_eval_d1(x_expr, z_expr))
    for m in s2[1:]:
        vars_list.append(sp.Symbol(f"z{m}"))
        eqs.append(sp_eval_u2(x_expr, y_expr, m) - sp_eval_u2(x_expr, y_expr, s2[0]))

    if not vars_list:
        return sp.Integer(1)

    subs = {xs: x, ys: y}
    for idx, m in enumerate(s2[1:]):
        subs[zvars[idx]] = z[m]
    J = sp.Matrix([[sp.diff(f, v).subs(subs) for v in vars_list] for f in eqs])
    return sp.simplify((-J).det())

def to_mp(expr):
    return mp.mpf(str(sp.N(expr, 280)))

def main():
    R = sp.Rational
    eqs = []

    def add_eq(kind, x, y, z, s0, s1, s2, disc=1):
        x = sp.simplify(x); y = sp.simplify(y); z = [sp.simplify(zk) for zk in z]
        # Exact symbolic checks
        assert sp.simplify(sum(z) - 1) == 0
        # 260-digit evaluation
        xm, ym = to_mp(x), to_mp(y)
        zm = [to_mp(zk) for zk in z]
        # Indifference & strict inequalities
        d0_sym = sp.simplify(sp_eval_d0(y, z))
        d1_sym = sp.simplify(sp_eval_d1(x, z))
        u2_sym = [sp.simplify(sp_eval_u2(x, y, k)) for k in range(4)]

        res_list = []
        slack_list = []

        if len(s0) == 2:
            assert d0_sym == 0, f"d0 != 0 for {kind}: {d0_sym}"
            res_list.append(abs(sum(((1 - ym) * D0[0][k] + ym * D0[1][k]) * zm[k] for k in range(4))))
            slack_list.extend([xm, 1 - xm])
        else:
            val = to_mp(d0_sym)
            sl = val if s0[0] == 1 else -val
            assert sl > mp.mpf("1e-6"), f"P0 slack fail {kind}: {sl}"
            slack_list.append(sl)

        if len(s1) == 2:
            assert d1_sym == 0, f"d1 != 0 for {kind}: {d1_sym}"
            res_list.append(abs(sum(((1 - xm) * D1[0][k] + xm * D1[1][k]) * zm[k] for k in range(4))))
            slack_list.extend([ym, 1 - ym])
        else:
            val = to_mp(d1_sym)
            sl = val if s1[0] == 1 else -val
            assert sl > mp.mpf("1e-6"), f"P1 slack fail {kind}: {sl}"
            slack_list.append(sl)

        u2m = [((1 - xm) * (1 - ym) * U2[0][0][k] + xm * (1 - ym) * U2[1][0][k]
                + (1 - xm) * ym * U2[0][1][k] + xm * ym * U2[1][1][k]) for k in range(4)]
        k0 = s2[0]
        for k in s2[1:]:
            assert sp.simplify(u2_sym[k] - u2_sym[k0]) == 0, f"u2 eq fail {kind}"
            res_list.append(abs(u2m[k] - u2m[k0]))
        for k in s2:
            assert zm[k] > mp.mpf("1e-6"), f"z[{k}] <= 0 in {kind}"
            slack_list.append(zm[k])
        for k in range(4):
            if k not in s2:
                sl = u2m[k0] - u2m[k]
                assert sl > mp.mpf("1e-6"), f"P2 slack fail {kind} k={k}: {sl}"
                slack_list.append(sl)

        det_sym = support_neg_jac_det(x, y, z, s0, s1, s2)
        det_m = to_mp(det_sym)
        assert abs(det_m) > mp.mpf("1e-9"), f"singular Jacobian in {kind}"
        idx = 1 if det_m > 0 else -1

        eqs.append({
            "kind": kind, "s0": s0, "s1": s1, "s2": s2, "disc": int(disc),
            "x_sym": str(x), "y_sym": str(y), "z_sym": [str(zk) for zk in z],
            "x": x, "y": y, "z": z, "xm": xm, "ym": ym, "zm": zm,
            "idx": idx, "det_sym": str(det_sym),
            "max_res": float(max(res_list)) if res_list else 0.0,
            "min_slack": float(min(slack_list)),
        })

    # 1) Pure (1,1,1)
    for i in range(2):
        for j in range(2):
            k = max(range(4), key=lambda m: U2[i][j][m])
            if (D0[j][k] > 0) == (i == 1) and (D1[i][k] > 0) == (j == 1):
                z = [R(1 if m == k else 0) for m in range(4)]
                add_eq("(1,1,1)", R(i), R(j), z, [i], [j], [k])

    # 2) (2,2,1)
    for k in range(4):
        dx = D1[1][k] - D1[0][k]; dy = D0[1][k] - D0[0][k]
        if dx != 0 and dy != 0:
            x = R(-D1[0][k], dx); y = R(-D0[0][k], dy)
            if 0 < x < 1 and 0 < y < 1:
                u = [sp_eval_u2(x, y, m) for m in range(4)]
                if all(u[k] > u[m] for m in range(4) if m != k):
                    z = [R(1 if m == k else 0) for m in range(4)]
                    add_eq("(2,2,1)", x, y, z, [0, 1], [0, 1], [k])

    # 3) (1,2,2), (2,1,2), (2,2,2)
    for k1 in range(4):
        for k2 in range(k1 + 1, 4):
            # (1,2,2)
            for i in range(2):
                e0 = U2[i][0][k2] - U2[i][0][k1]; e1 = U2[i][1][k2] - U2[i][1][k1]
                dy = e1 - e0; dz = D1[i][k2] - D1[i][k1]
                if dy != 0 and dz != 0:
                    y = R(-e0, dy); zb = R(-D1[i][k1], dz)
                    if 0 < y < 1 and 0 < zb < 1:
                        z = [R(0)] * 4; z[k1] = 1 - zb; z[k2] = zb
                        u = [sp_eval_u2(R(i), y, m) for m in range(4)]
                        d0v = sp_eval_d0(y, z)
                        if all(u[k1] > u[m] for m in range(4) if m not in (k1, k2)) and ((d0v > 0) == (i == 1)):
                            add_eq("(1,2,2)", R(i), y, z, [i], [0, 1], [k1, k2])
            # (2,1,2)
            for j in range(2):
                e0 = U2[0][j][k2] - U2[0][j][k1]; e1 = U2[1][j][k2] - U2[1][j][k1]
                dx = e1 - e0; dz = D0[j][k2] - D0[j][k1]
                if dx != 0 and dz != 0:
                    x = R(-e0, dx); zb = R(-D0[j][k1], dz)
                    if 0 < x < 1 and 0 < zb < 1:
                        z = [R(0)] * 4; z[k1] = 1 - zb; z[k2] = zb
                        u = [sp_eval_u2(x, R(j), m) for m in range(4)]
                        d1v = sp_eval_d1(x, z)
                        if all(u[k1] > u[m] for m in range(4) if m not in (k1, k2)) and ((d1v > 0) == (j == 1)):
                            add_eq("(2,1,2)", x, R(j), z, [0, 1], [j], [k1, k2])
            # (2,2,2)
            a00, a10, a01, a11 = sp_bilin(D0[0][k1], D0[1][k1], D0[0][k2], D0[1][k2])
            b00, b10, b01, b11 = sp_bilin(D1[0][k1], D1[1][k1], D1[0][k2], D1[1][k2])
            c00, c10, c01, c11 = sp_bilin(
                U2[0][0][k2] - U2[0][0][k1], U2[1][0][k2] - U2[1][0][k1],
                U2[0][1][k2] - U2[0][1][k1], U2[1][1][k2] - U2[1][1][k1],
            )
            nx0, nx1, dx0, dx1 = -b00, -b01, b10, b11
            ny0, ny1, dy0, dy1 = -a00, -a01, a10, a11
            pm = lambda p0, p1, q0, q1: (p0 * q0, p0 * q1 + p1 * q0, p1 * q1)
            t0, t1, t2, t3 = pm(dx0, dx1, dy0, dy1), pm(nx0, nx1, dy0, dy1), pm(dx0, dx1, ny0, ny1), pm(nx0, nx1, ny0, ny1)
            q0 = c00 * t0[0] + c10 * t1[0] + c01 * t2[0] + c11 * t3[0]
            q1 = c00 * t0[1] + c10 * t1[1] + c01 * t2[1] + c11 * t3[1]
            q2 = c00 * t0[2] + c10 * t1[2] + c01 * t2[2] + c11 * t3[2]
            disc = q1 * q1 - 4 * q2 * q0
            if q2 != 0 and disc > 0:
                fac = sp.factorint(disc)
                sqf = 1
                for p, e in fac.items():
                    if e % 2 == 1: sqf *= p
                for sgn in (-1, 1):
                    zb = sp.radsimp((-q1 + sgn * sp.sqrt(disc)) / (2 * q2))
                    x = sp.radsimp((nx0 + nx1 * zb) / (dx0 + dx1 * zb))
                    y = sp.radsimp((ny0 + ny1 * zb) / (dy0 + dy1 * zb))
                    if 0 < to_mp(x) < 1 and 0 < to_mp(y) < 1 and 0 < to_mp(zb) < 1:
                        u1 = to_mp(sp_eval_u2(x, y, k1))
                        if all(u1 > to_mp(sp_eval_u2(x, y, m)) + mp.mpf("1e-9") for m in range(4) if m not in (k1, k2)):
                            z = [sp.Integer(0)] * 4; z[k1] = sp.radsimp(1 - zb); z[k2] = zb
                            add_eq("(2,2,2)", x, y, z, [0, 1], [0, 1], [k1, k2], disc=sqf)

    # 4) (2,2,3)
    for k1, k2, k3, k4 in [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 3, 1), (1, 2, 3, 0)]:
        c00, c10, c01, c11 = sp_bilin(
            U2[0][0][k2] - U2[0][0][k1], U2[1][0][k2] - U2[1][0][k1],
            U2[0][1][k2] - U2[0][1][k1], U2[1][1][k2] - U2[1][1][k1],
        )
        d00, d10, d01, d11 = sp_bilin(
            U2[0][0][k3] - U2[0][0][k1], U2[1][0][k3] - U2[1][0][k1],
            U2[0][1][k3] - U2[0][1][k1], U2[1][1][k3] - U2[1][1][k1],
        )
        A2 = d10 * c11 - d11 * c10
        A1 = (d00 * c11 + d10 * c01) - (d01 * c10 + d11 * c00)
        A0 = d00 * c01 - d01 * c00
        disc = A1 * A1 - 4 * A2 * A0
        if A2 != 0 and disc > 0:
            fac = sp.factorint(disc)
            sqf = 1
            for p, e in fac.items():
                if e % 2 == 1: sqf *= p
            for sgn in (-1, 1):
                x = sp.radsimp((-A1 + sgn * sp.sqrt(disc)) / (2 * A2))
                y = sp.radsimp(-(c00 + c10 * x) / (c01 + c11 * x))
                if 0 < to_mp(x) < 1 and 0 < to_mp(y) < 1:
                    ks = [k1, k2, k3]
                    w0 = [(1 - y) * D0[0][m] + y * D0[1][m] for m in ks]
                    w1 = [(1 - x) * D1[0][m] + x * D1[1][m] for m in ks]
                    M = sp.Matrix([[w0[1] - w0[0], w0[2] - w0[0]], [w1[1] - w1[0], w1[2] - w1[0]]])
                    det = sp.radsimp(M.det())
                    if det != 0:
                        z1 = sp.radsimp((-w0[0] * M[1, 1] + w1[0] * M[0, 1]) / det)
                        z2 = sp.radsimp((-M[0, 0] * w1[0] + M[1, 0] * w0[0]) / det)
                        z0 = sp.radsimp(1 - z1 - z2)
                        if to_mp(z0) > 0 and to_mp(z1) > 0 and to_mp(z2) > 0:
                            if to_mp(sp_eval_u2(x, y, k1)) > to_mp(sp_eval_u2(x, y, k4)) + mp.mpf("1e-9"):
                                z = [sp.Integer(0)] * 4; z[k1] = z0; z[k2] = z1; z[k3] = z2
                                add_eq("(2,2,3)", x, y, z, [0, 1], [0, 1], [k1, k2, k3], disc=sqf)

    # Pairwise L_inf separation
    min_sep = mp.mpf("1e9")
    for a in range(len(eqs)):
        for b in range(a + 1, len(eqs)):
            va = [eqs[a]["xm"], eqs[a]["ym"]] + eqs[a]["zm"]
            vb = [eqs[b]["xm"], eqs[b]["ym"]] + eqs[b]["zm"]
            d = max(abs(u - v) for u, v in zip(va, vb))
            if d < min_sep: min_sep = d

    idx_sum = sum(e["idx"] for e in eqs)
    pos_cnt = sum(1 for e in eqs if e["idx"] == 1)
    neg_cnt = sum(1 for e in eqs if e["idx"] == -1)
    max_res = max(e["max_res"] for e in eqs)
    min_sl = min(e["min_slack"] for e in eqs)

    assert len(eqs) == 29, f"Expected 29 equilibria, got {len(eqs)}"
    assert idx_sum == 1, f"Expected index sum +1, got {idx_sum}"
    assert max_res < 1e-250, f"Residual too large: {max_res}"
    assert float(min_sep) > 1e-4, f"Separation too small: {float(min_sep)}"

    print(f"[PASS] G29 symbolically & 260-digit verified: {len(eqs)} strictly regular Nash equilibria!")
    print(f"       Exact Shapley index sum = +{idx_sum} ({pos_cnt} positive, {neg_cnt} negative)")
    print(f"       Max 260-digit residual  = {max_res:.3e}")
    print(f"       Min strict slack        = {min_sl:.6f}")
    print(f"       Min L_inf separation    = {float(min_sep):.6f}")

    from collections import Counter
    print("       By support type:", dict(Counter(e["kind"] for e in eqs)))
    print("       (2,2,3) indices:", [(e["s2"], e["idx"]) for e in eqs if e["kind"] == "(2,2,3)"])

    # Export clean JSON (with exact rational coefficients a + b*sqrt(D) for Lean codegen!)
    out = []
    for idx_i, e in enumerate(eqs):
        out.append({
            "id": idx_i + 1, "kind": e["kind"], "s0": e["s0"], "s1": e["s1"], "s2": e["s2"],
            "disc": e["disc"], "idx": e["idx"],
            "x_sym": e["x_sym"], "y_sym": e["y_sym"], "z_sym": e["z_sym"],
            "x_approx": float(e["xm"]), "y_approx": float(e["ym"]), "z_approx": [float(v) for v in e["zm"]],
            "min_slack": e["min_slack"],
        })
    import os
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "exact29_data.json")
    with open(out_path, "w") as f:
        json.dump({"d0": D0, "d1": D1, "u2": U2, "count": len(out), "index_sum": idx_sum, "equilibria": out}, f, indent=2)

if __name__ == "__main__":
    main()
