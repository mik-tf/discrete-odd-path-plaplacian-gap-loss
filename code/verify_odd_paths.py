"""Pure-Python high-precision verification (mpmath + numpy, zero scipy) for odd-path p-Laplacian gap loss."""
from fractions import Fraction
import os
import sys

import mpmath as mp
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import check, finish

mp.mp.dps = 50


def bisection_mp(fn, a, b, tol=mp.mpf("1e-44"), max_iter=200):
    fa = fn(a)
    fb = fn(b)
    if fa == 0:
        return a
    if fb == 0:
        return b
    assert fa * fb < 0, f"Bracket does not change sign: f({a})={fa}, f({b})={fb}"
    lo, hi = mp.mpf(a), mp.mpf(b)
    flo = fa
    for _ in range(max_iter):
        mid = (lo + hi) / 2
        if abs(hi - lo) <= tol:
            return mid
        fmid = fn(mid)
        if fmid == 0:
            return mid
        if flo * fmid < 0:
            hi = mid
        else:
            lo = mid
            flo = fmid
    return (lo + hi) / 2


def phi_mp(s, a):
    if s == 0:
        return mp.mpf(0)
    return mp.sign(s) * (mp.fabs(s) ** a)


def half_shoot_mp(m, p, lam, t=mp.mpf(0), quad_coeff=mp.mpf(0), side=-1):
    """Shoot from endpoint side*m toward center 0; return (y_center, F_last, interior_vals)."""
    a = p - 1
    inv_a = mp.mpf(1) / a
    u = [mp.mpf(0)] * (m + 1)
    u[0] = mp.mpf(1)
    F = mp.mpf(0)
    for idx in range(m):
        j = side * m - side * idx
        V_j = t * j + quad_coeff * (j ** 2)
        F = F + (lam - V_j) * phi_mp(u[idx], a)
        u[idx + 1] = u[idx] - phi_mp(F, inv_a)
    return u[-1], F, u[:-1]


def verify_p3_witness():
    t_f = Fraction(1, 10000)
    e_f = Fraction(1, 1000000)
    t_mp = mp.mpf(t_f.numerator) / t_f.denominator
    e_mp = mp.mpf(e_f.numerator) / e_f.denominator
    l_L = 1 - 2 * e_mp
    l_R = 1 - e_mp

    def R_p3(lam):
        b = lam + t_mp
        d = lam - t_mp
        U = b ** 2 - 1
        V = 1 - d ** 2
        return -b + d * mp.sqrt(U / V) + lam * mp.sqrt(U)

    val_L = R_p3(l_L)
    val_R = R_p3(l_R)
    check("P3_bracket_left", val_L < -mp.mpf(1) / 200, f"R(1-2e) = {mp.nstr(val_L, 12)}")
    check("P3_bracket_right", val_R > mp.mpf(3) / 1000, f"R(1-e) = {mp.nstr(val_R, 12)}")

    lam2 = bisection_mp(R_p3, l_L, l_R, tol=mp.mpf("1e-46"))
    b = lam2 + t_mp
    d = lam2 - t_mp
    U = b ** 2 - 1
    V = 1 - d ** 2
    u = [mp.mpf(1), -U, -U / V]
    a = mp.mpf("0.5")
    res0 = phi_mp(u[0] - u[1], a) + (-t_mp - lam2) * phi_mp(u[0], a)
    res1 = phi_mp(u[1] - u[0], a) + phi_mp(u[1] - u[2], a) - lam2 * phi_mp(u[1], a)
    res2 = phi_mp(u[2] - u[1], a) + (t_mp - lam2) * phi_mp(u[2], a)
    max_res = max(abs(res0), abs(res1), abs(res2))
    check("P3_KKT_residual", max_res < mp.mpf("1e-42"), f"lam2={mp.nstr(lam2, 18)}, max_KKT_res={mp.nstr(max_res, 4)}")

    # Nodal plane quotient on 2001 points
    p_val = mp.mpf("1.5")
    max_plane = mp.mpf(0)
    for k in range(2001):
        th = mp.pi * k / 2000
        c1, c2 = mp.cos(th), mp.sin(th)
        v = [c1, c2 * u[1], c2 * u[2]]
        num = abs(v[1] - v[0]) ** p_val + abs(v[2] - v[1]) ** p_val - t_mp * abs(v[0]) ** p_val + t_mp * abs(v[2]) ** p_val
        den = abs(v[0]) ** p_val + abs(v[1]) ** p_val + abs(v[2]) ** p_val
        q = num / den
        if q > max_plane:
            max_plane = q
    check("P3_nodal_plane", max_plane <= lam2 + mp.mpf("1e-45"), f"max_plane={mp.nstr(max_plane, 16)} <= lam2")

    # Ground-state eigenvalue via positive shooting F_right(lam) = 0
    def ground_F(lam):
        u_g = [mp.mpf(1), mp.mpf(0), mp.mpf(0)]
        F = (lam + t_mp) * phi_mp(u_g[0], a)
        u_g[1] = u_g[0] - phi_mp(F, mp.mpf(2))
        F = F + lam * phi_mp(u_g[1], a)
        u_g[2] = u_g[1] - phi_mp(F, mp.mpf(2))
        F_end = F + (lam - t_mp) * phi_mp(u_g[2], a)
        return F_end

    lam1 = bisection_mp(ground_F, -(t_mp ** 3), mp.mpf(0), tol=mp.mpf("1e-46"))
    gap = lam2 - lam1
    C_p3 = mp.mpf(1) / (2 * (mp.mpf("0.5") ** p_val))
    pred_gap = 1 - C_p3 * (t_mp ** p_val)
    check("P3_ground_floor", lam1 >= -(t_mp ** 3) and lam1 < 0, f"lam1={mp.nstr(lam1, 14)}")
    check("P3_gap_loss", gap < 1, f"gap={mp.nstr(gap, 16)}, 1 - C*t^1.5={mp.nstr(pred_gap, 16)}")


def solve_odd_path_pair(m, p_float, t_float, quad=False):
    p = mp.mpf(str(p_float))
    a = p - 1
    t = mp.mpf(str(t_float))
    q_coeff = (t ** 2) if quad else mp.mpf(0)

    # Free second mode L (first zero of half_shoot_mp(m, p, lam, 0) in (0, 2])
    scan_lams = [mp.mpf(k) / 100 for k in range(1, 205)]
    y_vals = [half_shoot_mp(m, p, lv)[0] for lv in scan_lams]
    L = None
    for i in range(len(scan_lams) - 1):
        if y_vals[i] * y_vals[i + 1] <= 0:
            L = bisection_mp(lambda lv: half_shoot_mp(m, p, lv)[0], scan_lams[i], scan_lams[i + 1], tol=mp.mpf("1e-42"))
            break
    assert L is not None

    _, F, w = half_shoot_mp(m, p, L)
    assert all(x > 0 for x in w), f"Free half-mode must be strictly positive for m={m}, p={p_float}"
    A = sum(w[idx] ** p for idx in range(m)) / (a * F)
    B = sum((m - idx) * (w[idx] ** p) for idx in range(m)) / (a * F)
    C_pred = L * (B ** p) / (2 * a * F * A)

    def R_full(lam):
        yL, FL, _ = half_shoot_mp(m, p, lam, t, q_coeff, side=-1)
        yR, FR, _ = half_shoot_mp(m, p, lam, t, q_coeff, side=1)
        if yL >= 0 or yR <= 0:
            return mp.nan
        r = -yL / yR
        return -FL + (r ** a) * FR - lam * phi_mp(yL, a)

    # Bracket around L - C_pred * t^p
    c_grid = [C_pred * mp.mpf(k) / 10 for k in range(2, 22)]
    lams = [L - c * (t ** p) for c in c_grid]
    vals = [R_full(lv) for lv in lams]
    lam2 = None
    for i in range(len(lams) - 1):
        if not mp.isnan(vals[i]) and not mp.isnan(vals[i + 1]) and vals[i] * vals[i + 1] <= 0:
            lam2 = bisection_mp(R_full, lams[i + 1], lams[i], tol=mp.mpf("1e-42"))
            break
    assert lam2 is not None, f"Failed to bracket lam2 for m={m}, p={p_float}, t={t_float}"

    # Ground state shooting from -m to +m
    def ground_end_flux(lam, return_vec=False):
        u = [mp.mpf(0)] * (2 * m + 1)
        u[0] = mp.mpf(1)
        F_cur = mp.mpf(0)
        for idx in range(2 * m):
            j = -m + idx
            V_j = t * j + q_coeff * (j ** 2)
            F_cur = F_cur + (lam - V_j) * phi_mp(u[idx], a)
            u[idx + 1] = u[idx] - phi_mp(F_cur, mp.mpf(1) / a)
        V_end = t * m + q_coeff * (m ** 2)
        res = F_cur + (lam - V_end) * phi_mp(u[-1], a)
        return (res, u) if return_vec else res

    lam1_lo = -mp.mpf("0.5") if quad else -mp.mpf(2 * m) * t
    lam1_hi = mp.mpf(2 * m * m) * (t ** 2) + mp.mpf("1e-12") if quad else mp.mpf("1e-15")
    lam1 = bisection_mp(ground_end_flux, lam1_lo, lam1_hi, tol=mp.mpf("1e-42"))
    _, u_g = ground_end_flux(lam1, return_vec=True)
    assert all(x > 0 for x in u_g), f"Ground state must be strictly positive for m={m}, p={p_float}"
    yL, _, uL = half_shoot_mp(m, p, lam2, t, q_coeff, side=-1)
    yR, _, uR = half_shoot_mp(m, p, lam2, t, q_coeff, side=1)
    assert all(x > 0 for x in uL) and yL < 0 and yR > 0 and all(x > 0 for x in uR), "Assembled mode lacks exact 1 sign change"
    gap = lam2 - lam1
    C_num = (L - gap) / (t ** p)
    return float(L), float(C_pred), float(C_num), float(gap - L)


def verify_general_odd_paths():
    for m in (1, 2, 3):
        for p_val in (1.25, 1.50, 1.75):
            t1 = 1e-7 if p_val < 1.4 else 1e-4
            t2 = t1 * 0.25
            L, C_pred, C_1, diff_lin = solve_odd_path_pair(m, p_val, t1, quad=False)
            _, _, C_2, _ = solve_odd_path_pair(m, p_val, t2, quad=False)
            _, _, _, diff_quad = solve_odd_path_pair(m, p_val, t1, quad=True)
            err1 = abs(C_1 - C_pred) / C_pred
            err2 = abs(C_2 - C_pred) / C_pred
            ok = (diff_lin < 0.0) and (diff_quad < 0.0) and (err2 < err1)
            check(
                f"P{2*m+1}_p{p_val:.2f}",
                ok,
                f"L={L:.6f}, C_pred={C_pred:.6f}, C(t)={C_1:.6f}, C(t/4)={C_2:.6f}, strict_cvx_dg={diff_quad:+.3e}",
            )


if __name__ == "__main__":
    verify_p3_witness()
    verify_general_odd_paths()
    finish("verify_odd_paths.py")
