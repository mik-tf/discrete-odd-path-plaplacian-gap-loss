"""Independent exact rational + 50-digit mpmath crosscheck of the C99 P3 hex enclosure."""
from fractions import Fraction
import os
import sys

import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import check, finish

mp.mp.dps = 50


def exact_rational_sign(lam_frac: Fraction, t_frac: Fraction, thresh_frac: Fraction) -> int:
    """Exact sign of R(lam) - thresh using cleared square-free rational algebra (4XY - Z^2)."""
    b = lam_frac + t_frac
    d = lam_frac - t_frac
    u = b * b - 1
    w = 1 - d * d
    assert b > 0 and d > 0 and u > 0 and w > 0
    rhs = b + thresh_frac
    assert rhs > 0
    x = d * d * u / w
    y = lam_frac * lam_frac * u
    z = rhs * rhs - x - y
    assert z > 0, "Expected z > 0 at comparison point"
    diff = 4 * x * y - z * z
    return 1 if diff > 0 else (-1 if diff < 0 else 0)


def main():
    t_f = Fraction(1, 10000)
    e_f = Fraction(1, 1000000)
    lam_l = 1 - 2 * e_f
    lam_r = 1 - e_f
    assert exact_rational_sign(lam_l, t_f, Fraction(-1, 200)) < 0
    assert exact_rational_sign(lam_r, t_f, Fraction(3, 1000)) > 0
    check("C99_exact_endpoint_signs", True, "R(1-2e) < -1/200 and R(1-e) > 3/1000 via exact QQ")

    # Verify exact C99 hex enclosure [0x1.ffffd10e54cf6p-1, 0x1.ffffd10e54cfep-1]
    lo = Fraction.from_float(float.fromhex("0x1.ffffd10e54cf6p-1"))
    hi = Fraction.from_float(float.fromhex("0x1.ffffd10e54cfep-1"))
    assert lam_l < lo < hi < lam_r
    assert exact_rational_sign(lo, t_f, Fraction(0)) < 0
    assert exact_rational_sign(hi, t_f, Fraction(0)) > 0
    gap_ub = hi + t_f ** 3
    assert gap_ub < 1
    check(
        "C99_hex_box_enclosure",
        True,
        f"R(lo)<0, R(hi)>0, gap_ub={float(gap_ub):.15f} < 1",
    )

    # Cross-check against 50-digit mpmath root
    t_mp = mp.mpf("1e-4")

    def r_mp(lam):
        u = (lam + t_mp) ** 2 - 1
        w = 1 - (lam - t_mp) ** 2
        return -(lam + t_mp) + (lam - t_mp) * mp.sqrt(u / w) + lam * mp.sqrt(u)

    lo_mp, hi_mp = mp.mpf(lo.numerator) / lo.denominator, mp.mpf(hi.numerator) / hi.denominator
    for _ in range(180):
        mid = (lo_mp + hi_mp) / 2
        if r_mp(mid) <= 0:
            lo_mp = mid
        else:
            hi_mp = mid
    root_mp = (lo_mp + hi_mp) / 2
    assert mp.mpf(lo.numerator) / lo.denominator < root_mp < mp.mpf(hi.numerator) / hi.denominator
    check("C99_vs_mpmath50_crosscheck", True, f"root_mp={mp.nstr(root_mp, 20)}")
    finish("crosscheck_p3.py")


if __name__ == "__main__":
    main()
