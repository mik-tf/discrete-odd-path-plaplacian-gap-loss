---
title: "Why a small tilt shrinks the fundamental gap of an odd chain with subquadratic springs"
description: "A plain-language introduction to the paper: on any odd chain of beads with a subquadratic spring law, a gentle uniform slope lowers the gap between the lowest two tones instead of raising it."
author: "Michaël Perreault"
date: "2026-12-31"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header-includes:
  - \usepackage{float}
  - \floatplacement{figure}{H}
header_title: "Small-tilt gap loss on odd chains"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** A vibrating chain of beads has a lowest tone and a second tone, and the difference between them is its fundamental gap. For ordinary springs, adding any bowl-shaped or uniformly tilted potential pushes the two tones farther apart. When the spring law is subquadratic ($1 < p < 2$), a small uniform tilt brings the two lowest tones closer together on every odd chain (raising both tones by a common tilt baseline while lowering the gap between them). The reason is that the middle bead sits completely still in the second tone of a uniform chain, creating a steep response when the nodal point is displaced off-center by the tilt. This text explains the mechanism with simple pictures and accompanies a research paper by the same author that contains the full proofs.

**Keywords.** discrete p-Laplacian; fundamental gap; path graphs; convex potential; nodal point.

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25840099](https://doi.org/10.5281/zenodo.25840099). This text is licensed under CC BY 4.0.*

# The gap between two tones {#sec.tones}

Imagine an odd number of beads arranged in a straight line and connected to their nearest neighbors by springs, with both ends left free to move. When the chain vibrates in its lowest tone, all beads move together in one direction. When it vibrates in its second tone, the two halves move in opposite directions, and the single bead right in the middle stays perfectly still.

The difference between the second energy level and the first is called the *fundamental gap*. For standard Hookean springs (the quadratic law $p = 2$), adding an external potential that curves upward, or even a straight tilted ramp, can only widen or preserve this gap. That discrete comparison rule was proved by Jarret and Jordan [JJ14], forming the discrete path-graph counterpart to the Dirichlet fundamental gap bounds on convex Euclidean domains and intervals [SWYY85; Lav94; AC11].

# What changes when springs are subquadratic {#sec.subquadratic}

Now replace the ordinary spring energy $|u_{j+1} - u_j|^2$ by a subquadratic power $|u_{j+1} - u_j|^p$ with $1 < p < 2$. Here $\phi_p(u_0) = \mathrm{sign}(u_0)|u_0|^{p-1}$ has infinite slope at $u_0 = 0$: for a tiny target flux $f > 0$, the direct vertex displacement satisfies $|u_0| = f^{1/(p-1)} \ll f$ (for instance $|u_0| = f^2$ at $p = 3/2$). Conversely, shifting $u_0$ off zero by $O(t)$ produces an $O(t^{p-1})$ vertex source that strictly outweighs an $O(t)$ linear-tilt flux imbalance, forcing the two half-modes to rescale unevenly by $1 - O(t^{p-1})$.

In a uniform chain with $p = 3/2$ and three beads, the second tone has amplitudes $(1, 0, -1)$ and energy $1$. Because the middle bead sits at zero amplitude, the two halves pull on it equally from opposite sides while both adjacent differences remain nonzero. Now apply a tiny centered linear tilt $V_j = t j$ that pulls the left bead down slightly and pushes the right bead up slightly.

# The steep response at the center {#sec.center}

With a small centered tilt $t > 0$, the ground tone barely moves: its general proved energy floor drops by at most $C_{m,p} t^{p/(p-1)}$, which specializes on the 3-vertex witness at $p = 3/2$ to $t^3 = 10^{-12}$ (at $t = 10^{-4}$, the computed shift is $-3.333 \times 10^{-13}$).

The second tone reacts much more strongly. Letting $L := \lambda_{2,p}(0)$ denote the free fundamental gap of the uniform chain and $A, B > 0$ denote the positive half-path sensitivities defined in the accompanying paper, left and right shooting near the centered level $\lambda_2$ give
$$y_L = -B t + A(L - \lambda_2) + O(t^2), \qquad y_R = B t + A(L - \lambda_2) + O(t^2),$$
so matching $u_0 = y_L = -r y_R$ across the window places the matched center value asymptotically at $u_0 \sim -B t$ (of size $O(t)$). Because that $O(t)$ displacement gives a steep vertex source $|u_0|^{p-1} \propto t^{p-1}$ that outscales the unscaled $O(t)$ tilt mismatch in the shooting fluxes, the right half-mode rescales by $r = 1 - O(t^{p-1})$ and drops the centered second energy level by $C t^p + o(t^p)$ for a positive constant $C$. Since $1 < p < 2$, we have $p < p/(p - 1)$, so $t^p$ is much larger than $t^{p/(p-1)}$ when $t$ is small. The centered second tone drops faster than the centered first tone, and the fundamental gap shrinks below its free value.

![Left: the center residual $R(\lambda)$ on the 3-vertex path ($p = 3/2, t = 10^{-4}$) crosses zero strictly inside the bracket $(1 - 2\cdot 10^{-6}, 1 - 10^{-6})$. Right: the free second mode ($u_0 = 0$) compared with a tilted mode showing the off-center shift $u_0 < 0$.\label{fig:intro_p3}](figures/fig1_p3_witness.png){width=73%}

<!-- audio-description
Figure 1 shows two panels side by side. The left panel plots the center matching residual R(lambda) times 10^3 against (lambda - 1) times 10^6, crossing zero at lambda_2^* near -1.399 between the certified bounds. The right panel compares the symmetric free second mode on three vertices (passing through zero at j = 0) with the tilted mode, whose center value shifts below zero.
-->

Figure \ref{fig:intro_p3} summarizes this central shooting mechanism on three beads: left and right half-mode shots meet only when $u_0 < 0$ is slightly negative, forcing the asymmetry that lowers the second energy level.

# Every odd chain follows the same rule {#sec.odd}

The exact same mechanism works on any odd path with $2m + 1$ beads ($m \ge 1$) and any exponent $1 < p < 2$. On every odd path, symmetry forces the free second mode to vanish at the middle vertex $j = 0$, while remaining strictly nonzero everywhere else. Differentiating the half-path shooting equation around the free mode gives exact explicit formulas for how the center value reacts to both energy and tilt, pinning down the leading gap drop $C t^p$.

Adding a gentle bowl-shaped curve $t^2 j^2$ makes the potential strictly discrete-convex, yet shifts the gap by at most $O(t^2)$, which is still smaller than $O(t^p)$ when $p < 2$. Figure \ref{fig:intro_scaling} shows the linear-tilt $t^p$ power-law drop and normalized coefficient $C_{\mathrm{num}}(t) := (L - \mathrm{gap}(t))/t^p$ across chains of 3, 5, and 7 beads.

![Left: gap loss $L - \mathrm{gap}(t)$ versus tilt slope $t$ on log-log axes matching the predicted $C t^p$ scaling across 3-, 5-, and 7-vertex paths. Right: normalized coefficient $C_{\mathrm{num}}(t)/C$ converging to $1$ as $t \to 0^+$ at $p = 1.50$.\label{fig:intro_scaling}](figures/fig2_gap_scaling.png){width=73%}

<!-- audio-description
Figure 2 shows two panels side by side. The left panel displays log-log curves of gap loss L - gap(t) against tilt slope t for 3-, 5-, and 7-vertex paths matching the predicted C t^p lines. The right panel shows the ratio C_num(t)/C converging upward toward 1.0 as t shrinks toward 10^-6 for p = 1.50.
-->

Figure \ref{fig:intro_scaling} confirms the predicted $O(t^p)$ linear-tilt scaling across all three odd chain lengths, while Table 1 and the $O(t^2)$ perturbation bound in the accompanying paper (combining nodal-domain identification on trees [DPT22] with the half-path construction) show that strict convexity from $+t^2 j^2$ keeps the gap strictly below its free value.

# Scope {#sec.scope}

The theorem proves gap loss for every odd path graph ($2m + 1$ vertices) and every subquadratic exponent $1 < p < 2$ when the tilt slope $t > 0$ is sufficiently small. Even path graphs have no middle vertex where the free second mode vanishes, and exponents $p \ge 2$ do not make $t^p$ dominate $t^{p/(p-1)}$; both cases lie outside the scope of this work.

# How the proof is checked {#sec.check}

The general odd-path theorem is proved analytically in the accompanying paper and checked across 3-, 5-, and 7-vertex paths in 50-digit arithmetic. For the 3-vertex witness at $p = 3/2$ and $t = 10^{-4}$, nine core shooting, Karush-Kuhn-Tucker (KKT) stationarity, nodal-plane, and ground-floor statements declared in `Challenge.lean` are proved in the compiled Lean 4 library `DiscreteOddPathGap` with zero `sorry` and only standard axioms. Independently, a directed-rounding C99 interval certifier (without transcendental math calls) encloses the endpoint bracket, root box, and KKT stationarity residuals, checks 128 nodal-plane directions to tolerance, and uses the proved `-t^3` floor to bound the gap below `1`.

# Concluding remarks {#sec.conclusion}

When a discrete nonlinear spring law has exponent $1 < p < 2$, symmetry on an odd chain creates a central node that magnifies small linear tilts from an $O(t^2)$ effect into an $O(t^p)$ drop. Even strictly discrete-convex potentials cannot prevent the fundamental gap from falling below its free value.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Michael Jarret and Stephen P. Jordan, whose proof of the linear discrete convex fundamental gap bound in *The Fundamental Gap for a Class of Schrödinger Operators on Path and Hypercube Graphs*, led us to the subquadratic odd-path counterexample on which the paper is built.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google), ChatGPT (OpenAI), Grok (xAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

*Odd-Path Subquadratic Fundamental Gap Loss for the Discrete Neumann p-Laplacian (1 < p < 2)*, Michaël Perreault. Research paper, version 1.0, 2026-12-30 (in the same archive as this text). It contains the exact statements, the proofs, the Lean 4 project, the C99 certifier and the Python scripts.

# References {#sec.refs .unnumbered}

- **[AC11]** B. Andrews, J. Clutterbuck, *Proof of the fundamental gap conjecture*, J. Amer. Math. Soc. **24** (2011), no. 3, 899-916, doi:10.1090/S0894-0347-2011-00699-1.
- **[DPT22]** P. Deidda, M. Putti, F. Tudisco, *Nodal domain count for the generalized graph $p$-Laplacian*, Appl. Comput. Harmon. Anal. **64** (2023), 1-32, doi:10.1016/j.acha.2022.12.003, arXiv:2201.01248.
- **[JJ14]** M. Jarret, S. P. Jordan, *The fundamental gap for a class of Schrödinger operators on path and hypercube graphs*, arXiv:1403.1473 (2014).
- **[Lav94]** R. B. Lavine, *The eigenvalue gap for one-dimensional convex potentials*, Proc. Amer. Math. Soc. **121** (1994), no. 3, 815-821, doi:10.1090/S0002-9939-1994-1185270-4.
- **[SWYY85]** I. M. Singer, B. Wong, S.-T. Yau, S. S.-T. Yau, *An estimate of the gap of the first two eigenvalues in the Schrödinger operator*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) **12** (1985), no. 2, 319-333.
