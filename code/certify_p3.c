/*
 * No-transcendental C99 directed-rounding interval certifier for the 3-vertex
 * discrete Neumann p-Laplacian counterexample at p = 3/2, t = 1e-4, e = 1e-6.
 *
 * Uses IEEE-754 binary64 directed rounding via <fenv.h> (fesetround) with
 * volatile barriers, compiled with:
 *   -std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin
 *   -frounding-math -ftrapping-math
 * No <math.h> / libm transcendental calls are used (-lm only for <fenv.h>).
 */

#include <assert.h>
#include <errno.h>
#include <fenv.h>
#include <float.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Assumes IEEE-754 (IEC 60559) binary64 rounding semantics in <fenv.h> */
#if FLT_RADIX != 2 || DBL_MANT_DIG != 53 || DBL_MIN_EXP != -1021 || DBL_MAX_EXP != 1024
#error "Requires IEEE-754 binary64 (radix 2, 53-bit significand, exp -1021..1024)"
#endif
typedef char check_binary64_storage[(sizeof(double) == 8 && CHAR_BIT == 8) ? 1 : -1];

typedef struct {
    double lo;
    double hi;
} iv_t;

static int set_round_checked(int mode, int *ok) {
    if (fesetround(mode) != 0 || fegetround() != mode) {
        *ok = 0;
        return 0;
    }
    return 1;
}

static int is_finite_d(double x) {
    return (x == x) && ((x - x) == 0.0);
}

static double down_add(double a, double b, int *ok) {
    set_round_checked(FE_DOWNWARD, ok);
    volatile double va = a, vb = b;
    volatile double r = va + vb;
    set_round_checked(FE_TONEAREST, ok);
    return r;
}

static double up_add(double a, double b, int *ok) {
    set_round_checked(FE_UPWARD, ok);
    volatile double va = a, vb = b;
    volatile double r = va + vb;
    set_round_checked(FE_TONEAREST, ok);
    return r;
}

static double down_sub(double a, double b, int *ok) {
    set_round_checked(FE_DOWNWARD, ok);
    volatile double va = a, vb = b;
    volatile double r = va - vb;
    set_round_checked(FE_TONEAREST, ok);
    return r;
}

static double up_sub(double a, double b, int *ok) {
    set_round_checked(FE_UPWARD, ok);
    volatile double va = a, vb = b;
    volatile double r = va - vb;
    set_round_checked(FE_TONEAREST, ok);
    return r;
}

static double down_mul(double a, double b, int *ok) {
    set_round_checked(FE_DOWNWARD, ok);
    volatile double va = a, vb = b;
    volatile double r = va * vb;
    set_round_checked(FE_TONEAREST, ok);
    return r;
}

static double up_mul(double a, double b, int *ok) {
    set_round_checked(FE_UPWARD, ok);
    volatile double va = a, vb = b;
    volatile double r = va * vb;
    set_round_checked(FE_TONEAREST, ok);
    return r;
}

static double down_div(double a, double b, int *ok) {
    set_round_checked(FE_DOWNWARD, ok);
    volatile double va = a, vb = b;
    volatile double r = va / vb;
    set_round_checked(FE_TONEAREST, ok);
    return r;
}

static double up_div(double a, double b, int *ok) {
    set_round_checked(FE_UPWARD, ok);
    volatile double va = a, vb = b;
    volatile double r = va / vb;
    set_round_checked(FE_TONEAREST, ok);
    return r;
}

static double min2(double a, double b) { return a < b ? a : b; }
static double max2(double a, double b) { return a > b ? a : b; }
static double dabs(double x) { return x < 0.0 ? -x : x; }

static iv_t iv_pt(double x) {
    iv_t r = {x, x};
    return r;
}

static iv_t iv_from_str(const char *s, int *ok) {
    char *end1 = NULL, *end2 = NULL;
    double lo, hi;
    set_round_checked(FE_DOWNWARD, ok);
    errno = 0;
    lo = strtod(s, &end1);
    if (errno != 0 || end1 == s || *end1 != '\0' || !is_finite_d(lo)) {
        *ok = 0;
    }
    set_round_checked(FE_UPWARD, ok);
    errno = 0;
    hi = strtod(s, &end2);
    if (errno != 0 || end2 == s || *end2 != '\0' || !is_finite_d(hi)) {
        *ok = 0;
    }
    set_round_checked(FE_TONEAREST, ok);
    if (lo > hi) {
        *ok = 0;
    }
    iv_t r = {lo, hi};
    return r;
}

static iv_t iv_add(iv_t a, iv_t b, int *ok) {
    iv_t r = {down_add(a.lo, b.lo, ok), up_add(a.hi, b.hi, ok)};
    return r;
}

static iv_t iv_sub(iv_t a, iv_t b, int *ok) {
    iv_t r = {down_sub(a.lo, b.hi, ok), up_sub(a.hi, b.lo, ok)};
    return r;
}

static iv_t iv_neg(iv_t a) {
    iv_t r = {-a.hi, -a.lo};
    return r;
}

static iv_t iv_mul(iv_t a, iv_t b, int *ok) {
    double l0 = down_mul(a.lo, b.lo, ok);
    double l1 = down_mul(a.lo, b.hi, ok);
    double l2 = down_mul(a.hi, b.lo, ok);
    double l3 = down_mul(a.hi, b.hi, ok);
    double u0 = up_mul(a.lo, b.lo, ok);
    double u1 = up_mul(a.lo, b.hi, ok);
    double u2 = up_mul(a.hi, b.lo, ok);
    double u3 = up_mul(a.hi, b.hi, ok);
    iv_t r = {min2(min2(l0, l1), min2(l2, l3)), max2(max2(u0, u1), max2(u2, u3))};
    return r;
}

static iv_t iv_sq(iv_t a, int *ok) {
    if (a.lo >= 0.0) {
        iv_t r = {down_mul(a.lo, a.lo, ok), up_mul(a.hi, a.hi, ok)};
        return r;
    }
    if (a.hi <= 0.0) {
        iv_t r = {down_mul(a.hi, a.hi, ok), up_mul(a.lo, a.lo, ok)};
        return r;
    }
    double m = max2(-a.lo, a.hi);
    iv_t r = {0.0, up_mul(m, m, ok)};
    return r;
}

static iv_t iv_div(iv_t a, iv_t b, int *ok) {
    if (b.lo <= 0.0) {
        *ok = 0;
        return iv_pt(0.0);
    }
    double l0 = down_div(a.lo, b.lo, ok);
    double l1 = down_div(a.lo, b.hi, ok);
    double u0 = up_div(a.hi, b.lo, ok);
    double u1 = up_div(a.hi, b.hi, ok);
    iv_t r = {min2(l0, l1), max2(u0, u1)};
    return r;
}

static double iv_sqrt_lo(double a, int *ok) {
    if (a < 0.0 || !is_finite_d(a)) {
        *ok = 0;
        return 0.0;
    }
    if (a == 0.0) return 0.0;
    double lo = 0.0;
    double hi = (a > 1.0) ? a : 1.0;
    for (int i = 0; i < 70; ++i) {
        double mid = lo + 0.5 * (hi - lo);
        if (mid == lo || mid == hi) break;
        if (up_mul(mid, mid, ok) <= a) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    if (up_mul(lo, lo, ok) > a) {
        *ok = 0;
    }
    return lo;
}

static double iv_sqrt_hi(double b, int *ok) {
    if (b < 0.0 || !is_finite_d(b)) {
        *ok = 0;
        return 0.0;
    }
    if (b == 0.0) return 0.0;
    double lo = 0.0;
    double hi = (b > 1.0) ? b : 1.0;
    for (int i = 0; i < 70; ++i) {
        double mid = lo + 0.5 * (hi - lo);
        if (mid == lo || mid == hi) break;
        if (down_mul(mid, mid, ok) >= b) {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    if (down_mul(hi, hi, ok) < b) {
        *ok = 0;
    }
    return hi;
}

static iv_t iv_sqrt(iv_t x, int *ok) {
    if (x.lo < 0.0) {
        *ok = 0;
        return iv_pt(0.0);
    }
    iv_t r = {iv_sqrt_lo(x.lo, ok), iv_sqrt_hi(x.hi, ok)};
    return r;
}

static iv_t iv_abs(iv_t x) {
    if (x.lo >= 0.0) return x;
    if (x.hi <= 0.0) return iv_neg(x);
    iv_t r = {0.0, max2(-x.lo, x.hi)};
    return r;
}

static iv_t iv_phi32(iv_t x, int *ok) {
    double lo = (x.lo >= 0.0) ? iv_sqrt_lo(x.lo, ok) : -iv_sqrt_hi(-x.lo, ok);
    double hi = (x.hi >= 0.0) ? iv_sqrt_hi(x.hi, ok) : -iv_sqrt_lo(-x.hi, ok);
    iv_t r = {lo, hi};
    return r;
}

static iv_t iv_pow32(iv_t x, int *ok) {
    iv_t ax = iv_abs(x);
    iv_t s = iv_sqrt(ax, ok);
    return iv_mul(ax, s, ok);
}

typedef struct {
    double t_sign;          /* +1.0 nominal, -1.0 sabotaged */
    double left_l_override; /* <= 0 means use 1 - 2e */
    double right_l_override;/* <= 0 means use 1 - e */
    double target_gap_ub;   /* nominal 1.0 */
} config_t;

static iv_t eval_R(iv_t lam, iv_t t_iv, double t_sign, int *ok) {
    iv_t ts = iv_mul(iv_pt(t_sign), t_iv, ok);
    iv_t b = iv_add(lam, ts, ok);
    iv_t d = iv_sub(lam, ts, ok);
    iv_t one = iv_pt(1.0);
    iv_t U = iv_sub(iv_sq(b, ok), one, ok);
    iv_t V = iv_sub(one, iv_sq(d, ok), ok);
    if (U.lo <= 0.0 || V.lo <= 0.0 || d.lo <= 0.0) {
        *ok = 0;
        return iv_pt(0.0);
    }
    iv_t sU = iv_sqrt(U, ok);
    iv_t sUV = iv_sqrt(iv_div(U, V, ok), ok);
    iv_t term1 = iv_neg(b);
    iv_t term2 = iv_mul(d, sUV, ok);
    iv_t term3 = iv_mul(lam, sU, ok);
    return iv_add(iv_add(term1, term2, ok), term3, ok);
}

static int run_certifier(const config_t *cfg, int quiet) {
    int ok = 1;
    iv_t one = iv_pt(1.0);
    /* Exact integer directed division for rational constants */
    iv_t t_iv = iv_div(one, iv_pt(10000.0), &ok);
    iv_t e_iv = iv_div(one, iv_pt(1000000.0), &ok);
    iv_t t_str = iv_from_str("0.0001", &ok);
    if (!ok || t_str.lo > t_iv.hi || t_iv.lo > t_str.hi) {
        if (!quiet) fprintf(stderr, "FAIL: strtod/rational consistency for t failed\n");
        return 1;
    }

    /* R2 directed-rounding and reciprocal checks (rejects nearest-only rounding) */
    iv_t d8 = iv_div(iv_pt(8.0), iv_pt(100000000.0), &ok);
    iv_t inv_d8 = iv_div(one, d8, &ok);
    if (!ok || !(inv_d8.lo < 12500000.0 && 12500000.0 < inv_d8.hi)) {
        if (!quiet) fprintf(stderr, "FAIL: reciprocal check d=8e-8 failed\n");
        return 1;
    }
    iv_t inv_3 = iv_div(one, iv_pt(3.0), &ok);
    if (!ok || !(inv_3.lo < inv_3.hi) ||
        inv_3.lo != 0x1.5555555555555p-2 ||
        inv_3.hi != 0x1.5555555555556p-2 ||
        up_mul(inv_3.lo, 3.0, &ok) > 1.0 ||
        down_mul(inv_3.hi, 3.0, &ok) < 1.0) {
        if (!quiet) fprintf(stderr, "FAIL: directed-rounding 1/3 check failed\n");
        return 1;
    }

    iv_t l_left = (cfg->left_l_override > 0.0)
        ? iv_pt(cfg->left_l_override)
        : iv_sub(one, iv_mul(iv_pt(2.0), e_iv, &ok), &ok);
    iv_t l_right = (cfg->right_l_override > 0.0)
        ? iv_pt(cfg->right_l_override)
        : iv_sub(one, e_iv, &ok);

    if (!ok || l_left.hi >= l_right.lo) {
        if (!quiet) fprintf(stderr, "FAIL: degenerate bracket\n");
        return 1;
    }

    /* Check positivity of U, V, d across the full bracket interval [l_left.lo, l_right.hi] */
    iv_t bracket = {l_left.lo, l_right.hi};
    iv_t R_full_chk = eval_R(bracket, t_iv, cfg->t_sign, &ok);
    (void)R_full_chk;
    if (!ok) {
        if (!quiet) fprintf(stderr, "FAIL: positivity check across bracket failed\n");
        return 1;
    }

    /* Outward rational thresholds -1/200 and +3/1000 */
    iv_t neg_1_200 = iv_div(iv_pt(-1.0), iv_pt(200.0), &ok);
    iv_t pos_3_1000 = iv_div(iv_pt(3.0), iv_pt(1000.0), &ok);
    iv_t R_L = eval_R(l_left, t_iv, cfg->t_sign, &ok);
    iv_t R_R = eval_R(l_right, t_iv, cfg->t_sign, &ok);
    if (!ok || !(R_L.hi < neg_1_200.lo) || !(R_R.lo > pos_3_1000.hi)) {
        if (!quiet) fprintf(stderr, "FAIL: bracket sign condition violated\n");
        return 1;
    }

    /* Bisect to tight root enclosure */
    double lo = l_left.lo;
    double hi = l_right.hi;
    for (int iter = 0; iter < 60; ++iter) {
        double mid = lo + 0.5 * (hi - lo);
        if (mid == lo || mid == hi) break;
        iv_t Rm = eval_R(iv_pt(mid), t_iv, cfg->t_sign, &ok);
        if (!ok) {
            if (!quiet) fprintf(stderr, "FAIL: eval_R failed during bisection\n");
            return 1;
        }
        if (Rm.hi < 0.0) {
            lo = mid;
        } else if (Rm.lo > 0.0) {
            hi = mid;
        } else {
            break;
        }
    }

    iv_t lam_box = {lo, hi};
    iv_t R_lo_pt = eval_R(iv_pt(lo), t_iv, cfg->t_sign, &ok);
    iv_t R_hi_pt = eval_R(iv_pt(hi), t_iv, cfg->t_sign, &ok);
    if (!ok || !(R_lo_pt.hi < 0.0) || !(R_hi_pt.lo > 0.0)) {
        if (!quiet) fprintf(stderr, "FAIL: tight root enclosure does not strictly bracket 0\n");
        return 1;
    }

    /* KKT residual enclosure on nominal potential V = (-t, 0, +t) */
    iv_t b = iv_add(lam_box, t_iv, &ok);
    iv_t d = iv_sub(lam_box, t_iv, &ok);
    iv_t U = iv_sub(iv_sq(b, &ok), one, &ok);
    iv_t V = iv_sub(one, iv_sq(d, &ok), &ok);
    iv_t u0 = one;
    iv_t u1 = iv_neg(U);
    iv_t u2 = iv_neg(iv_div(U, V, &ok));

    if (!ok || !(u0.lo > 0.0 && u1.hi < 0.0 && u2.hi < u1.lo)) {
        if (!quiet) fprintf(stderr, "FAIL: sign-change condition on u failed\n");
        return 1;
    }

    iv_t kkt0 = iv_add(iv_phi32(iv_sub(u0, u1, &ok), &ok),
                       iv_mul(iv_sub(iv_neg(t_iv), lam_box, &ok), iv_phi32(u0, &ok), &ok), &ok);
    iv_t kkt1 = iv_add(iv_add(iv_phi32(iv_sub(u1, u0, &ok), &ok),
                              iv_phi32(iv_sub(u1, u2, &ok), &ok), &ok),
                       iv_mul(iv_neg(lam_box), iv_phi32(u1, &ok), &ok), &ok);
    iv_t kkt2 = iv_add(iv_phi32(iv_sub(u2, u1, &ok), &ok),
                       iv_mul(iv_sub(t_iv, lam_box, &ok), iv_phi32(u2, &ok), &ok), &ok);

    if (!ok || !(kkt0.lo <= 0.0 && 0.0 <= kkt0.hi) ||
        !(kkt1.lo <= 0.0 && 0.0 <= kkt1.hi) ||
        !(kkt2.lo <= 0.0 && 0.0 <= kkt2.hi)) {
        if (!quiet) fprintf(stderr, "FAIL: KKT residual enclosure does not contain 0\n");
        return 1;
    }
    double max_kkt_abs = max2(max2(dabs(kkt0.lo), dabs(kkt0.hi)),
                              max2(max2(dabs(kkt1.lo), dabs(kkt1.hi)),
                                   max2(dabs(kkt2.lo), dabs(kkt2.hi))));
    if (max_kkt_abs > 1e-10) {
        if (!quiet) fprintf(stderr, "FAIL: KKT residual enclosure too wide\n");
        return 1;
    }

    /* Nodal-plane Rayleigh quotient sample check across signed directions (128 angles) */
    for (int k = 0; k < 128; ++k) {
        /* Rational slope parameter s in (-1, 1] covering both opposite and same-sign c1, c2 */
        double s = -1.0 + 2.0 * ((double)k + 0.5) / 128.0;
        double c1 = 1.0 - dabs(s);
        double c2 = s;
        iv_t v0 = iv_pt(c1);
        iv_t v1 = iv_mul(iv_pt(c2), u1, &ok);
        iv_t v2 = iv_mul(iv_pt(c2), u2, &ok);
        iv_t num = iv_add(iv_add(iv_pow32(iv_sub(v1, v0, &ok), &ok),
                                 iv_pow32(iv_sub(v2, v1, &ok), &ok), &ok),
                          iv_sub(iv_mul(t_iv, iv_pow32(v2, &ok), &ok),
                                 iv_mul(t_iv, iv_pow32(v0, &ok), &ok), &ok), &ok);
        iv_t den = iv_add(iv_add(iv_pow32(v0, &ok), iv_pow32(v1, &ok), &ok),
                          iv_pow32(v2, &ok), &ok);
        iv_t diff = iv_sub(num, iv_mul(lam_box, den, &ok), &ok);
        /* Require strictly nonpositive upper bound or interval straddling zero within tiny box width */
        if (!ok || diff.lo > 0.0 || diff.hi > 1e-11) {
            if (!quiet) fprintf(stderr, "FAIL: nodal plane sample exceeded tolerance\n");
            return 1;
        }
    }

    /* Ground-state floor -t^3 and gap upper bound */
    iv_t t3 = iv_mul(t_iv, iv_sq(t_iv, &ok), &ok);
    iv_t lam1_floor = iv_neg(t3);
    iv_t gap_ub = iv_sub(lam_box, lam1_floor, &ok);
    if (!ok || !(gap_ub.hi < cfg->target_gap_ub)) {
        if (!quiet) fprintf(stderr, "FAIL: certified gap upper bound not strictly below target\n");
        return 1;
    }

    if (!quiet) {
        printf("P3_CERT p=3/2 t=1e-4 e=1e-6 status=PASS\n");
        printf("inv_8e8=[%a, %a]\n", inv_d8.lo, inv_d8.hi);
        printf("inv_3=[%a, %a]\n", inv_3.lo, inv_3.hi);
        printf("R_left=[%a, %a]\n", R_L.lo, R_L.hi);
        printf("R_right=[%a, %a]\n", R_R.lo, R_R.hi);
        printf("lam2_enclosure=[%a, %a]\n", lam_box.lo, lam_box.hi);
        printf("u1=[%a, %a] u2=[%a, %a]\n", u1.lo, u1.hi, u2.lo, u2.hi);
        printf("kkt0=[%a, %a] kkt1=[%a, %a] kkt2=[%a, %a]\n",
               kkt0.lo, kkt0.hi, kkt1.lo, kkt1.hi, kkt2.lo, kkt2.hi);
        printf("lam1_floor=[%a, %a] gap_ub=[%a, %a]\n",
               lam1_floor.lo, lam1_floor.hi, gap_ub.lo, gap_ub.hi);
    }
    return 0;
}

static int run_selftest(void) {
    config_t control = {1.0, 0.0, 0.0, 1.0};
    int rc_control = run_certifier(&control, 1);
    assert(rc_control == 0);
    if (rc_control != 0) {
        fprintf(stderr, "SELFTEST FAIL: unsabotaged control failed\n");
        return 1;
    }
    printf("[selftest] unsabotaged control: PASS (rc=0)\n");

    config_t m1 = {1.0, 0.999999, 0.9999995, 1.0};
    int rc_m1 = run_certifier(&m1, 1);
    assert(rc_m1 != 0);
    if (rc_m1 == 0) {
        fprintf(stderr, "SELFTEST FAIL: mutant 1 (positive left bracket) unexpectedly passed\n");
        return 1;
    }
    printf("[selftest] mutant 1 (wrong left bracket): REJECTED as expected\n");

    config_t m2 = {1.0, 0.9999975, 0.999998, 1.0};
    int rc_m2 = run_certifier(&m2, 1);
    assert(rc_m2 != 0);
    if (rc_m2 == 0) {
        fprintf(stderr, "SELFTEST FAIL: mutant 2 (negative right bracket) unexpectedly passed\n");
        return 1;
    }
    printf("[selftest] mutant 2 (wrong right bracket): REJECTED as expected\n");

    config_t m3 = {-1.0, 0.0, 0.0, 1.0};
    int rc_m3 = run_certifier(&m3, 1);
    assert(rc_m3 != 0);
    if (rc_m3 == 0) {
        fprintf(stderr, "SELFTEST FAIL: mutant 3 (flipped tilt sign) unexpectedly passed\n");
        return 1;
    }
    printf("[selftest] mutant 3 (flipped tilt sign): REJECTED as expected\n");

    config_t m4 = {1.0, 0.0, 0.0, 0.999997};
    int rc_m4 = run_certifier(&m4, 1);
    assert(rc_m4 != 0);
    if (rc_m4 == 0) {
        fprintf(stderr, "SELFTEST FAIL: mutant 4 (impossible gap target) unexpectedly passed\n");
        return 1;
    }
    printf("[selftest] mutant 4 (impossible gap target): REJECTED as expected\n");

    printf("SELFTEST PASS: control accepted and all 4 sabotaged mutants rejected\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--selftest") == 0) {
        return run_selftest();
    }
    config_t cfg = {1.0, 0.0, 0.0, 1.0};
    return run_certifier(&cfg, 0);
}
