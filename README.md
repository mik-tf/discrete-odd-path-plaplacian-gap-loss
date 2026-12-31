# Odd-Path Subquadratic Fundamental Gap Loss for the Discrete Neumann p-Laplacian (1 < p < 2)

Michaël Perreault, ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658), Independent researcher.

Version 1.0.1, 2026-12-31. (DOI: [10.5281/zenodo.25840099](https://doi.org/10.5281/zenodo.25840099))

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25840099.svg)](https://doi.org/10.5281/zenodo.25840099)

For the linear discrete Laplacian ($p = 2$) on a path graph with a discrete-convex potential, Jarret and Jordan proved that the fundamental gap never drops below the free gap $2(1 - \cos(\pi/N))$. We prove that for every subquadratic exponent $1 < p < 2$ and every odd path graph on $2m + 1$ vertices ($m \ge 1$), this convex fundamental gap comparison fails unconditionally.

## Main results

- **Universal odd-path gap loss ($1 < p < 2$).** On every odd path graph on $2m + 1$ vertices ($m \ge 1$) with the discrete Neumann $p$-Laplacian ($1 < p < 2$, $a = p - 1$) and discrete-convex linear tilt potential $V_j^{(t)} = t(j + m) \ge 0$, the fundamental gap satisfies $\mathrm{gap}(t) = L - C t^p + o(t^p)$ as $t \to 0^+$, where $L > 0$ is the free gap and $C = L B^p / (2 a F A) > 0$ is given explicitly by the free half-path constants $F, A, B > 0$ in (5) of `paper.md`. Adding $t^2 j^2$ produces a strictly discrete-convex potential that still breaks $L$.
- **Certified 3-vertex witness ($p = 3/2$).** On the path graph on 3 vertices ($m = 1$) at $p = 3/2$ and $t = 10^{-4}$, there is a unique 1-sign-change eigenpair with centered eigenvalue $\lambda_2 \in (1 - 2\cdot 10^{-6}, 1 - 10^{-6})$, two-piece nodal plane Rayleigh quotient at most $\lambda_2$, centered ground-state floor $\lambda_1 \ge -10^{-12}$, and certified gap loss $\mathrm{gap}(t) < 1$.

Even path graphs lack a central nodal vertex in the free second eigenmode, and exponents $p \ge 2$ do not have $q = p/(p-1) > p$; both regimes lie outside the scope of this proof.

## Contents

| Path | What it is |
|:--|:--|
| `paper.md`, `discrete-odd-path-plaplacian-gap-loss.pdf` | the research paper |
| `intro/intro.md`, `intro/intro.pdf` | an introduction for non-specialists |
| `lean/` | Lean 4 project on Mathlib v4.36.0 with compact `Challenge.lean` boundary |
| `code/` | pure-Python verification, directed-rounding C99 certifier, and figure script |
| `figures/` | the two publication figures, as PDF and PNG |
| `results/` | verification outputs, boundary scan, Lean build log, and file checksums |
| `PROVENANCE.md` | how the paper was made and what has not been done |

## Verification

```
pip install -r code/requirements.txt
make check      # pure-Python verification and C99 certifier (no transcendental calls, -O0 == -O2 == UBSan)
make figures    # redraws the figures
make pdf        # needs pandoc and xelatex
make lean       # needs elan; downloads the Mathlib cache and runs leanchecker
```

The Lean 4 development declares nine core witness statements in `lean/Challenge.lean` (a 91-line statement boundary with `sorry` placeholders), proves them with zero `sorry` and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) in the compiled library `DiscreteOddPathGap`, and replays the theorem modules through `leanchecker`. Independently, the directed-rounding C99 certifier (using `-lm` only for `<fenv.h>` rounding control, with zero transcendental math calls) compiles with `-std=c99 -ffp-contract=off -mno-fma -fno-builtin`, produces zero FMA instructions, encloses the shooting bracket, root box, and KKT residuals, checks 128 nodal-plane directions to tolerance, uses the proved `-t^3` floor to bound the gap below `1` with byte-identical output across `-O0`, `-O2`, and UBSan/ASan, and rejects four sabotaged mutants.

## Cite as

Michaël Perreault, *Odd-Path Subquadratic Fundamental Gap Loss for the Discrete Neumann p-Laplacian (1 < p < 2)*, research paper, version 1.0.1, 2026. See `CITATION.cff`.

## Licenses

The text and figures are licensed under CC BY 4.0 (`LICENSE-paper.md`). The code and the Lean project are licensed under the MIT License (`LICENSE`).
