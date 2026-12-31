---
title: "Odd-Path Subquadratic Fundamental Gap Loss for the Discrete Neumann p-Laplacian (1 < p < 2)"
description: "For the discrete Neumann p-Laplacian on any odd path graph with exponent p strictly between 1 and 2, a discrete-convex linear tilt potential decreases the fundamental gap by C t^p + o(t^p) as t tends to zero from above, breaking the free gap bound. An explicit 3-vertex witness at p = 3/2 and t = 10^{-4} is certified in Lean 4 and directed-rounding C99 arithmetic."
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
header_title: "Subquadratic gap loss on odd paths"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** For the linear combinatorial Laplacian ($p = 2$) on a path graph with a discrete-convex potential, Jarret and Jordan proved that the fundamental spectral gap never falls below the free gap $2(1 - \cos(\pi/N))$. We prove that this convex gap comparison fails unconditionally on every odd path graph $P_{2m+1}$ ($m \ge 1$) for every subquadratic exponent $1 < p < 2$. Under the discrete-convex linear tilt potential $V_j^{(t)} = t(j + m) \ge 0$ on vertices $j \in \{-m, \dots, m\}$, the second eigenvalue shifts from $m t + L$ by $-C t^p + o(t^p)$ as $t \to 0^+$, whereas Young's inequality bounds the ground-state shift from $m t$ below by $-O(t^{p/(p-1)}) = o(t^p)$. Hence the fundamental gap satisfies $\mathrm{gap}(t) = L - C t^p + o(t^p)$, where $L = \lambda_{2,p}(0) > 0$ is the free gap and $C = L B^p / (2 a F A) > 0$ ($a = p - 1$) is determined explicitly by the free half-path constants $F, A, B > 0$ in (5). Because the vertex source map $\phi_p(u_0) = \mathrm{sign}(u_0)|u_0|^a$ matches a rescaled $O(t^a)$ balance across the shifted nodal vertex $u_0 = O(t)$, the centered level $\lambda_{2,p}(t j)$ drops by $C t^p + o(t^p)$ while both nonnegative-potential levels shift upward by $m t$. Adding $t^2 j^2$ produces strictly discrete-convex potentials that still break $L$. For the 3-vertex path at $p = 3/2$ and $t = 10^{-4}$, we construct an explicit witness with centered $\lambda_2 \in (1 - 2\cdot 10^{-6}, 1 - 10^{-6})$ and $\mathrm{gap}(t) < 1$: Lean 4 verifies nine core KKT, shooting, nodal-plane, and ground-floor inequalities for the witness, and directed-rounding C99 arithmetic certifies the endpoint bracket, root enclosure, KKT residuals, and derived gap bound (and checks 128 nodal-plane directions to tolerance).

**Keywords.** discrete p-Laplacian, fundamental gap, path graphs, Neumann boundary conditions, convex potential, Lean 4.

**MSC 2020.** 39A12 (primary); 35P15, 05C50, 47H05 (secondary).

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25840099](https://doi.org/10.5281/zenodo.25840099). Research paper. The text is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

```{=latex}
\newtheorem{proposition}[theorem]{Proposition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
```

# Introduction {#sec.intro}

## The discrete fundamental gap question {#sec.question}

On a compact convex Euclidean domain of diameter $D$ with Dirichlet boundary conditions and a convex potential $V$, Singer, Wong, Yau, and Yau [SWYY85] proved the comparison bound $\lambda_2(V) - \lambda_1(V) \ge \pi^2 / (4 D^2)$, Lavine [Lav94] established the sharp one-dimensional interval comparison $\lambda_2(V) - \lambda_1(V) \ge \lambda_2(0) - \lambda_1(0)$, and Andrews and Clutterbuck [AC11] proved the optimal Euclidean diameter bound $3\pi^2 / D^2$. On the discrete path graph on $N$ vertices with unit edge weights and counting vertex measure, Jarret and Jordan [JJ14] established the discrete analogue for the linear combinatorial Neumann Laplacian ($p = 2$): whenever the potential $V : \{1, \dots, N\} \to \mathbb R$ is discrete-convex ($V_{j+1} - 2 V_j + V_{j-1} \ge 0$ for $2 \le j \le N - 1$), the fundamental gap satisfies
$$\lambda_{2,2}(V) - \lambda_{1,2}(V) \ge 2\left(1 - \cos\frac{\pi}{N}\right). \tag{1}$$

Does the discrete convex gap comparison (1) extend to the nonlinear discrete Neumann $p$-Laplacian for $p \ne 2$? Using Krasnosel'skii's variational genus framework [Kra64], the spectral theory of the graph $p$-Laplacian was developed for spectral clustering by Bühler and Hein [BH09], extended to graph nodal domain counts and higher-order Cheeger inequalities by Tudisco and Hein [TH18], and sharpened for trees and forests by Deidda, Putti, and Tudisco [DPT22]. In particular, [DPT22] proved variational eigenvalue ordering and nodal domain counts on trees and forests whenever eigenfunctions do not vanish at any vertex, explicitly noting the degeneracy caused by zeros of eigenfunctions on internal vertices.

We prove here that for every exponent $1 < p < 2$, the subquadratic discrete Neumann $p$-Laplacian behaves in the opposite direction to (1) on every odd path graph $P_{2m+1}$ ($m \ge 1$). The very same central zero vertex $j = 0$ of the free second eigenfunction that is excluded from nonvanishing nodal theorems triggers a singular $O(t)$ unscaled flux mismatch under an arbitrarily small discrete-convex linear tilt potential $V_j^{(t)} = t(j + m) \ge 0$. Working with the centered tilt $V_j = t j$ (so $V^{(t)} = V + m t$ shifts every eigenvalue by $m t$ and leaves the gap unchanged), this mechanism causes an $O(t^p)$ drop in the centered second eigenvalue $\lambda_{2,p}(t j)$ that strictly dominates the $O(t^{p/(p-1)})$ drop in the centered ground state $\lambda_{1,p}(t j)$.

## Notation and main results {#sec.results}

Fix an integer $m \ge 1$ and let $P_{2m+1}$ be the odd path graph on the vertex set $\{-m, -m+1, \dots, m\}$ with unit-weight edges $\{j, j+1\}$ for $-m \le j \le m - 1$ and counting vertex measure. Fix $1 < p < 2$ and set
$$a := p - 1 \in (0, 1), \qquad q := \frac{p}{a} = \frac{p}{p - 1} > 2.$$
Let $\phi_p(s) := \mathrm{sign}(s)|s|^a$ for $s \in \mathbb R$ (with $\phi_p(0) = 0$), whose inverse is $\phi_p^{-1}(r) = \mathrm{sign}(r)|r|^{1/a}$. For a potential $V : \{-m, \dots, m\} \to \mathbb R$, the discrete Neumann $p$-Laplacian Rayleigh quotient on $u \in \mathbb R^{2m+1} \setminus \{0\}$ is
$$J_p(u; V) := \frac{\sum_{j=-m}^{m-1} |u_{j+1} - u_j|^p + \sum_{j=-m}^m V_j |u_j|^p}{\sum_{j=-m}^m |u_j|^p}. \tag{2}$$

Let $S_p := \{u \in \mathbb R^{2m+1} : \sum_{j=-m}^m |u_j|^p = 1\}$ be the unit $\ell^p$-sphere, and let $\gamma(K)$ denote the Krasnosel'skii genus of a compact symmetric subset $K = -K \subset S_p$. The variational eigenvalues are
$$\lambda_{k,p}(V) := \inf_{\substack{K \subset S_p \\ K = -K,\ \gamma(K) \ge k}} \max_{u \in K} J_p(u; V), \qquad k = 1, 2, \dots, 2m+1, \tag{3}$$
and the fundamental gap is $\mathrm{gap}(V) := \lambda_{2,p}(V) - \lambda_{1,p}(V)$. Critical points of $J_p(\cdot; V)$ on $S_p$ with Lagrange multiplier $\lambda$ satisfy the discrete Neumann $p$-Laplacian eigenvalue equations
$$\phi_p(u_j - u_{j-1}) + \phi_p(u_j - u_{j+1}) + (V_j - \lambda)\phi_p(u_j) = 0, \qquad -m \le j \le m, \tag{4}$$
with zero-flux boundary convention $\phi_p(u_{-m} - u_{-m-1}) := 0$ and $\phi_p(u_m - u_{m+1}) := 0$.

At $V \equiv 0$, $\lambda_{1,p}(0) = 0$ is attained by constant vectors, and the free fundamental gap is $L := \lambda_{2,p}(0) > 0$. As shown in Lemma \ref{lem:half}, $L$ is attained at the odd extension $w \in \mathbb R^{2m+1}$ ($w_0 = 0$, $w_{-j} = -w_j$, $w_{-m} = 1$, $w_j > 0$ for $j < 0$) of the ground state on the half-path $\{-m, \dots, 0\}$ with Dirichlet boundary condition at $0$. Define the positive constants
$$F := w_{-1}^a > 0, \qquad A := \frac{1}{a F} \sum_{j=-m}^{-1} w_j^p > 0, \qquad B := \frac{1}{a F} \sum_{j=-m}^{-1} (-j)\, w_j^p > 0, \tag{5}$$
and
$$C := \frac{L B^p}{2 a F A} > 0. \tag{6}$$
Note that shifting a potential $V$ by a constant $m t$ adds $m t$ identically to every variational eigenvalue $\lambda_{k,p}$ without changing $\mathrm{gap}(V)$; hence the nonnegative discrete-convex linear tilt potential $V_j^{(t)} := t(j + m) \ge 0$ has the exact same fundamental gap as the centered linear tilt $t j$.

```{=latex}
\begin{theorem}[Universal odd-path subquadratic gap loss]\label{thm:main}
```

Fix any integer $m \ge 1$ and any exponent $1 < p < 2$. Let $V_j^{(t)} := t(j + m) \ge 0$ on $P_{2m+1}$ ($j \in \{-m, \dots, m\}$). Then as $t \to 0^+$, the fundamental gap $\mathrm{gap}(t) := \lambda_{2,p}(V^{(t)}) - \lambda_{1,p}(V^{(t)})$ satisfies
$$\mathrm{gap}(t) = L - C t^p + o(t^p), \tag{7}$$
where $L = \lambda_{2,p}(0) > 0$ and $C > 0$ is given by (6). In particular, for all sufficiently small $t > 0$, $\mathrm{gap}(t) < L$. Moreover, the strictly discrete-convex potential $\widetilde{V}_j^{(t)} := t(j + m) + t^2 j^2 \ge 0$ also satisfies $\mathrm{gap}(\widetilde{V}^{(t)}) = L - C t^p + o(t^p) < L$ as $t \to 0^+$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.main
label: PROVED
-->

On the 3-vertex path $P_3$ ($m = 1$), the half-path has a single active vertex $j = -1$ with $w_{-1} = 1$, $w_0 = 0$, $L = F = 1$, $A = B = 1/a$, and $C = 1/(2 a^p)$. At $p = 3/2$ ($a = 1/2$, $q = 3$), we certify a concrete counterexample with explicit rational bounds.

```{=latex}
\begin{theorem}[Certified 3-vertex witness]\label{thm:witness}
```

On the 3-vertex path $P_3$ ($m = 1$) with $p = 3/2$, $t = 10^{-4}$, and $\epsilon = 10^{-6}$, let $V_j = t j$ on $j \in \{-1, 0, 1\}$ (equivalently $V_j^{(t)} = t(j + 1) \ge 0$ shifted by $+t$). Define on $[1 - 2\epsilon, 1 - \epsilon]$ the center shooting residual
$$R(\lambda) := -(\lambda + t) + (\lambda - t)\sqrt{\frac{(\lambda + t)^2 - 1}{1 - (\lambda - t)^2}} + \lambda \sqrt{(\lambda + t)^2 - 1}. \tag{8}$$
Then:
1. Across $\lambda \in [1 - 2\epsilon, 1 - \epsilon]$, $(\lambda + t)^2 - 1 > 0$, $1 - (\lambda - t)^2 > 0$, and $\lambda - t > 0$, with $R(1 - 2\epsilon) < -1/200$ and $R(1 - \epsilon) > 3/1000$.
2. There is a unique root $\lambda_2^* \in (1 - 2\epsilon, 1 - \epsilon)$ of $R(\lambda) = 0$ (numerically $\lambda_2^* \approx 0.999998600959$), yielding an exact 1-sign-change eigenpair $(\lambda_2^*, u^*)$ with $u^* = (1, -U, -U/W)$ where $U = (\lambda_2^* + t)^2 - 1 > 0$ and $W = 1 - (\lambda_2^* - t)^2 > 0$.
3. The two-piece nodal plane $\mathrm{span}\{(1, 0, 0), (0, -U, -U/W)\}$ has Rayleigh quotient $J_{3/2}(v; V) \le \lambda_2^*$ for all nonzero $v$ in the plane, so $\lambda_{2,3/2}(V) \le \lambda_2^* < 1 - \epsilon$.
4. The ground-state eigenvalue satisfies $\lambda_{1,3/2}(V) \ge -t^3 = -10^{-12}$ (equivalently $\lambda_{1,3/2}(V^{(t)}) \ge t - t^3$).
5. Consequently, the fundamental gap satisfies $\mathrm{gap}(t) \le \lambda_2^* + t^3 < 1 - \epsilon + t^3 < 1$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.witness
label: PROVED
-->

Section \ref{sec.free} establishes the free half-path characterization and variational simplicity on $P_{2m+1}$. Section \ref{sec.mainproof} proves Theorem \ref{thm:main} via implicit sensitivities of the half-path shot, two-sided flux matching across $j = 0$, the nodal-plane upper bound, and Young's inequality for the ground-state floor. Section \ref{sec.witness} proves Theorem \ref{thm:witness} and documents the Lean 4 formalization and C99 interval certifier without transcendental math library calls, and Section \ref{sec.numerics} presents high-precision checks across $m \in \{1, 2, 3\}$ and $p \in \{1.25, 1.50, 1.75\}$.

# Free spectrum and half-path shooting {#sec.free}

We begin by characterizing the free second variational eigenvalue $L = \lambda_{2,p}(0)$ and showing that all critical levels on $P_{2m+1}$ have simple genus-1 critical sets.

```{=latex}
\begin{lemma}[Free second eigenmode and half-path ground state]\label{lem:half}
```

Consider the half-path Dirichlet-Neumann quotient on $y = (y_{-m}, \dots, y_{-1}) \in \mathbb R^m \setminus \{0\}$ with $y_0 := 0$,
$$J_p^{\mathrm{half}}(y) := \frac{\sum_{j=-m}^{-2} |y_{j+1} - y_j|^p + |y_{-1}|^p}{\sum_{j=-m}^{-1} |y_j|^p}. \tag{9}$$
Its minimum $L := \min_{y \ne 0} J_p^{\mathrm{half}}(y) > 0$ is attained at a strictly decreasing positive vector $1 = w_{-m} > w_{-m+1} > \dots > w_{-1} > w_0 = 0$. Extending $w$ oddly to $P_{2m+1}$ by $w_0 = 0$ and $w_{-j} = -w_j$ yields an eigenfunction of (4) at $V \equiv 0$ with eigenvalue $\lambda_{2,p}(0) = L$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.half
label: PROVED
-->

*Proof of Lemma \ref{lem:half}.* By compactness of the unit sphere in $\mathbb R^m$, $J_p^{\mathrm{half}}$ attains a minimum $L \ge 0$ at some $w \ne 0$. Since $||a| - |b|| \le |a - b|$, replacing $w_j$ by $|w_j|$ does not increase $J_p^{\mathrm{half}}$, so we may assume $w_j \ge 0$ for all $j \in \{-m, \dots, -1\}$. If $L = 0$, then $w_{-1} = 0$ and $w_{j+1} - w_j = 0$ for all $j < -1$, forcing $w \equiv 0$, a contradiction; hence $L > 0$.

If $w_{j_0} = 0$ for some $j_0 \in \{-m, \dots, -1\}$, let $k \in \{-m, \dots, -1\}$ be an index where $w_k = 0$ adjacent to an entry $w_{k \pm 1} > 0$ (which exists since $w \not\equiv 0$). At $k$, the KKT condition for $J_p^{\mathrm{half}}$ gives $\phi_p(w_k - w_{k-1}) + \phi_p(w_k - w_{k+1}) = L \phi_p(w_k) = 0$ (dropping the left term if $k = -m$). If $k = -m$, then $\phi_p(-w_{-m+1}) = 0$, contradicting $w_{-m+1} > 0$. If $k > -m$, then $-\phi_p(w_{k-1}) - \phi_p(w_{k+1}) = 0$ with $w_{k-1}, w_{k+1} \ge 0$, forcing $w_{k-1} = w_{k+1} = 0$, again a contradiction. Thus $w_j > 0$ for all $j < 0$, and we normalize $w_{-m} = 1$.

Summing the KKT equations $\phi_p(w_i - w_{i-1}) + \phi_p(w_i - w_{i+1}) = L w_i^a$ from $i = -m$ to $j \le -1$ telescopes the interior edge fluxes and yields
$$F_j := \phi_p(w_j - w_{j+1}) = L \sum_{i=-m}^j w_i^a > 0, \qquad -m \le j \le -1. \tag{10}$$
Hence $w_j > w_{j+1}$ for every $-m \le j \le -1$, so $1 = w_{-m} > \dots > w_{-1} > w_0 = 0$. Extending $w$ oddly to $P_{2m+1}$ satisfies (4) at $j < 0$ by construction, at $j > 0$ by oddness of $\phi_p$, and at $j = 0$ because $\phi_p(0 - w_{-1}) + \phi_p(0 - w_1) = -\phi_p(w_{-1}) + \phi_p(w_{-1}) = 0 = L \phi_p(0)$.

To prove $\lambda_{2,p}(0) = L$, first define $w^+ := (w_{-m}, \dots, w_{-1}, 0, \dots, 0)$ and $w^- := (0, \dots, 0, -w_{-1}, \dots, -w_{-m})$. For any $(c_1, c_2) \ne (0, 0)$, $v = c_1 w^+ + c_2 w^-$ satisfies $v_0 = 0$, so both numerator and denominator of $J_p(v; 0)$ split cleanly across $j = 0$, giving $J_p(v; 0) = L$. The symmetric circle $K_0 = \{v / \|v\|_p : v \in \mathrm{span}\{w^+, w^-\} \setminus \{0\}\}$ has genus $\gamma(K_0) = 2$, so $\lambda_{2,p}(0) \le L$. Conversely, let $K \subset S_p$ be any compact symmetric set with $\gamma(K) \ge 2$. If $u_0 \ne 0$ for every $u \in K$, then $u \mapsto \mathrm{sign}(u_0) \in \{-1, 1\}$ would be an odd continuous map $K \to S^0$, forcing $\gamma(K) \le 1$, a contradiction. Therefore some $u^* \in K$ has $u_0^* = 0$, and at least one of its left or right halves is nonzero; by (9), $J_p(u^*; 0) \ge L$. Taking the infimum over $K$ gives $\lambda_{2,p}(0) \ge L$, so $\lambda_{2,p}(0) = L$. $\square$

The endpoint shooting map on a path graph determines every eigenfunction up to scalar scaling, which yields strict separation of $\lambda_{2,p}(0)$ from $\lambda_{3,p}(0)$.

```{=latex}
\begin{lemma}[Recurrence uniqueness and spectral simplicity]\label{lem:simple}
```

For every potential $V$ and every $\lambda \in \mathbb R$, the set of solutions $u \in \mathbb R^{2m+1}$ to (4) has dimension at most $1$ in the sense that $u$ is uniquely determined by $u_{-m}$: setting $F_{-m-1} := 0$, the forward recurrence
$$F_j = F_{j-1} + (\lambda - V_j)\phi_p(u_j), \qquad u_{j+1} = u_j - \phi_p^{-1}(F_j), \qquad -m \le j \le m - 1, \tag{11}$$
holds at every solution, and $F_{m-1} + (\lambda - V_m)\phi_p(u_m) = 0$. Consequently, the critical set of $J_p(\cdot; V)$ on $S_p$ at any level $\lambda$ contains at most one antipodal pair $\{\pm u / \|u\|_p\}$, so $\gamma \le 1$ and the variational eigenvalues (3) are strictly ordered: $\lambda_{1,p}(V) < \lambda_{2,p}(V) < \dots < \lambda_{2m+1,p}(V)$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.simple
label: PROVED
-->

*Proof of Lemma \ref{lem:simple}.* Rewriting (4) at $j = -m$ gives $\phi_p(u_{-m} - u_{-m+1}) = (\lambda - V_{-m})\phi_p(u_{-m}) = F_{-m}$, so $u_{-m+1} = u_{-m} - \phi_p^{-1}(F_{-m})$. Proceeding inductively from $j = -m$ to $m - 1$, $\phi_p(u_j - u_{j+1}) = -\phi_p(u_j - u_{j-1}) + (\lambda - V_j)\phi_p(u_j) = F_{j-1} + (\lambda - V_j)\phi_p(u_j) = F_j$, giving (11), and (4) at $j = m$ is $F_{m-1} + (\lambda - V_m)\phi_p(u_m) = 0$. If $u_{-m} = 0$, the recurrence forces $F_j = 0$ and $u_{j+1} = 0$ for all $j$, so $u \equiv 0$. Since $\phi_p$ and $\phi_p^{-1}$ are odd and homogeneous of degrees $a$ and $1/a$, scaling $u_{-m} \mapsto c u_{-m}$ scales $u$ by $c$. Hence at most one antipodal pair $\{\pm u/\|u\|_p\}$ in $S_p$ can be a critical point at level $\lambda$, which has genus $1$. (Pulling back $J_p(\cdot; V)$ along the odd $C^1$ diffeomorphism from the smooth Euclidean unit sphere $S^{2m} \to S_p$, $z \mapsto z/\|z\|_p$, whose inverse is $u \mapsto u/\|u\|_2$, gives an even $C^1$ functional $z \mapsto J_p(z; V)$ on the compact smooth manifold $S^{2m}$ for standard Ljusternik-Schnirelmann minimax.) By the Krasnosel'skii multiplicity theorem [Kra64], if $\lambda_{k,p}(V) = \lambda_{k+1,p}(V) = \lambda$, the critical set at level $\lambda$ must have genus at least $2$, a contradiction. Therefore $\lambda_{1,p}(V) < \dots < \lambda_{2m+1,p}(V)$. $\square$

# Proof of the universal odd-path gap loss {#sec.mainproof}

We now prove Theorem \ref{thm:main} in four steps, working with the centered tilt potential $V_j = t j$ (and later checking the $+t^2 j^2$ perturbation) so that $\mathrm{gap}(t)$ equals the gap of $V_j^{(t)} = t(j + m)$.

## Step 1: Half-path shooting and $C^1$ sensitivities away from zero {#sec.sensitivities}

Define the left half-path shooting map $S_L(\lambda, t)$ by starting at $u_{-m} = 1$, $F_{-m-1} = 0$ and running (11) for $j = -m, -m+1, \dots, -1$ with potential $V_j = t j$:
$$F_j = F_{j-1} + (\lambda - t j)\phi_p(u_j), \qquad u_{j+1} = u_j - \phi_p^{-1}(F_j), \qquad -m \le j \le -1.$$
This outputs the center value $y_L(\lambda, t) := u_0$ and incoming center flux $F_L(\lambda, t) := F_{-1}$. Symmetrically, define the right half-path shooting map $S_R(\lambda, t)$ from $u_m = 1$, $G_{m+1} = 0$ inward via
$$G_j = G_{j+1} + (\lambda - t j)\phi_p(u_j), \qquad u_{j-1} = u_j - \phi_p^{-1}(G_j), \qquad j = m, m-1, \dots, 1,$$
outputting $y_R(\lambda, t) := u_0$ and flux $F_R(\lambda, t) := G_1$. Note the reflection symmetry $S_R(\lambda, t) = S_L(\lambda, -t)$ because replacing $j \mapsto -j$ maps $t j$ to $(-t)(-j)$.

```{=latex}
\begin{lemma}[Implicit derivatives at the free level]\label{lem:derivs}
```

In an open neighborhood of $(\lambda, t) = (L, 0)$, the maps $y_L, F_L, y_R, F_R$ are $C^1$, with $y_L(L, 0) = y_R(L, 0) = 0$, $F_L(L, 0) = F_R(L, 0) = F > 0$, and exact partial derivatives at $(L, 0)$:
$$\partial_\lambda y_L(L, 0) = -A < 0, \qquad \partial_t y_L(L, 0) = -B < 0, \tag{12}$$
$$\partial_\lambda y_R(L, 0) = -A < 0, \qquad \partial_t y_R(L, 0) = +B > 0, \tag{13}$$
where $F, A, B$ are defined in (5).

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.derivs
label: PROVED
-->

*Proof of Lemma \ref{lem:derivs}.* At $(\lambda, t) = (L, 0)$, Lemma \ref{lem:half} gives $u_j = w_j > 0$ for all $-m \le j \le -1$ and $F_j > 0$ for all $-m \le j \le -1$. Because the left half-shot stops at $u_0$ without applying $\phi_p$ to $u_0$, every argument of $\phi_p$ and $\phi_p^{-1}$ along the recurrence is strictly positive in a neighborhood of $(L, 0)$. Since $s \mapsto s^a$ and $r \mapsto r^{1/a}$ are $C^\infty$ on $(0, \infty)$, $y_L$ and $F_L$ are $C^\infty$ near $(L, 0)$.

Differentiating $F_j = F_{j-1} + (\lambda - t j) u_j^a$ and $u_{j+1} = u_j - F_j^{1/a}$ at $(\lambda, t) = (L, 0)$ yields the variational system for $(du_j, dF_j)$ with $du_{-m} = 0$ and $dF_{-m-1} = 0$:
$$dF_j - dF_{j-1} = (d\lambda - j\, dt) w_j^a + a L w_j^{a-1} du_j, \qquad du_{j+1} - du_j = -\frac{1}{a} F_j^{(1/a) - 1} dF_j.$$
Since $F_j = (w_j - w_{j+1})^a$ and $\frac{1}{a} - 1 = \frac{1 - a}{a}$, we have $F_j^{(1/a)-1} = (w_j - w_{j+1})^{1-a}$, so
$$a (w_j - w_{j+1})^{a-1} (du_j - du_{j+1}) = dF_j.$$
Multiplying the $dF$-equation by $w_j$ and summing from $j = -m$ to $-1$ gives
$$\sum_{j=-m}^{-1} w_j (dF_j - dF_{j-1}) = \sum_{j=-m}^{-1} w_j^p (d\lambda - j\, dt) + a L \sum_{j=-m}^{-1} w_j^a du_j,$$
where $w_j \cdot w_j^a = w_j^p$ (since $p = a + 1$). Now apply summation by parts to the left-hand side using $dF_{-m-1} = 0$:
$$\sum_{j=-m}^{-1} w_j (dF_j - dF_{j-1}) = \sum_{j=-m}^{-2} (w_j - w_{j+1}) dF_j + w_{-1} dF_{-1}.$$
Substitute $w_j - w_{j+1} = F_j^{1/a}$ and $dF_j = a(w_j - w_{j+1})^{a-1}(du_j - du_{j+1})$ for $j \le -2$, and note at $j = -1$ that $w_{-1} = F_{-1}^{1/a}$ (since $w_0 = 0$) so $w_{-1} dF_{-1} = a w_{-1}^{a} (du_{-1} - du_0)$:
$$\sum_{j=-m}^{-1} w_j (dF_j - dF_{j-1}) = a \sum_{j=-m}^{-1} (w_j - w_{j+1})^a (du_j - du_{j+1}).$$
Summing by parts once more in $du$ with $du_{-m} = 0$ and $F_{-1} = w_{-1}^a = F$ produces
$$\sum_{j=-m}^{-1} w_j (dF_j - dF_{j-1}) = -a F\, du_0 + a \sum_{j=-m}^{-1} \big((w_j - w_{j+1})^a - (w_{j-1} - w_j)^a\big) du_j,$$
where the term $(w_{-m-1} - w_{-m})^a$ is absent. By the free KKT equation (4) at $w$, $(w_j - w_{j+1})^a - (w_{j-1} - w_j)^a = L w_j^a$. Hence the $du_j$ sums on both sides cancel identically, leaving
$$-a F\, dy_L = \sum_{j=-m}^{-1} w_j^p (d\lambda - j\, dt).$$
Dividing by $-a F$ gives (12), and reflection $S_R(\lambda, t) = S_L(\lambda, -t)$ gives (13). $\square$

## Step 2: Two-sided matching and the $O(t^a)$ center residual {#sec.matching}

To match a left shot $(u_j^{(L)})_{j=-m}^0$ (with $u_{-m}^{(L)} = 1$, $u_0^{(L)} = y_L$) and a right shot $(u_j^{(R)})_{j=0}^m$ (with $u_m^{(R)} = 1$, $u_0^{(R)} = y_R$) into a 1-sign-change eigenfunction of (4), we require $y_L$ and $y_R$ to have opposite signs so that scaling the right shot by $-r$, where $r := -y_L / y_R > 0$, aligns the center value $u_0 = y_L = -r y_R$.

By Lemma \ref{lem:derivs}, $(S_L, S_R)$ are $C^\infty$ near $(L, 0)$, so Taylor expansion with quadratic remainder gives
$$y_L(\lambda, t) = -B t + A(L - \lambda) + O\big(t^2 + (L - \lambda)^2\big),$$
and symmetrically on the right half-path,
$$y_R(\lambda, t) = B t + A(L - \lambda) + O\big(t^2 + (L - \lambda)^2\big). \tag{14}$$
Consequently, on a sufficiently small fixed neighborhood $U = \{(\lambda, t) : |\lambda - L| \le \eta,\, 0 < t \le t_0\}$, we have
$$y_R(\lambda, t) - y_L(\lambda, t) = 2 B t + O(t|\lambda - L| + t^2) > 0.$$
Every eigenpair $(\lambda, v)$ of $V_j = t j$ with $(\lambda, t) \in U$ satisfies $v_{-m} \ne 0$ and $v_m \ne 0$ (otherwise half-path recurrence forces $v \equiv 0$). Normalizing so $v_{-m} = 1$, continuity of the full recurrence near $(L, 0)$ (where $w_{-m} = 1 > 0$ and $w_m = -1 < 0$) keeps $v_m < 0$; hence $v_0 = y_L(\lambda, t)$ and $v_0 / v_m = y_R(\lambda, t)$ (by signed homogeneity of the right shot starting from $u_m^{(R)} = +1$). Because $v_m < 0$, $v_0 \ne 0$ forces $y_L$ and $y_R$ to have opposite signs, and $y_R - y_L > 0$ on $U$ excludes both $y_L = y_R = 0$ and $y_L \ge 0 \ge y_R$. Since $\partial_\lambda y_L = -A + O(t + |\lambda - L|) < -A/2$ and $\partial_\lambda y_R = -A + O(t + |\lambda - L|) < -A/2$ on $U$, the equations $y_L(\lambda, t) = 0$ and $y_R(\lambda, t) = 0$ have unique smooth zeros $\lambda_L^*(t) = L - \frac{B}{A} t + O(t^2)$ and $\lambda_R^*(t) = L + \frac{B}{A} t + O(t^2)$. Thus $y_L(\lambda, t) < 0 < y_R(\lambda, t)$ holds on the exact open matching interval $I_t := (\lambda_L^*(t), \lambda_R^*(t)) \subset (L - \eta, L + \eta)$, and every eigenpair in $U$ must lie at some $\lambda \in I_t$.

Under $y_L < 0 < y_R$, we glue $u_j := u_j^{(L)}$ for $j \le -1$, $u_0 := y_L < 0$, and $u_j := -r u_j^{(R)}$ for $j \ge 1$. This vector satisfies (4) at every $j \ne 0$ by homogeneity of $\phi_p$ (for $j \ge 1$, the negative scaling $-r < 0$ flips the signs of both $\phi_p(\Delta u)$ and $\phi_p(u_j)$ equally because $\phi_p$ is odd). At the center vertex $j = 0$, $\phi_p(u_0 - u_{-1}) = -\phi_p(u_{-1} - u_0) = -F_L$, $\phi_p(u_0 - u_1) = r^a \phi_p(u_1^{(R)} - u_0^{(R)}) = r^a F_R$ (because $u_1^{(R)} - u_0^{(R)} = \phi_p^{-1}(F_R)$), and $(0 - \lambda)\phi_p(u_0) = -\lambda \phi_p(y_L) = +\lambda |y_L|^a$. Hence the center KKT equation (4) at $j = 0$ is $R(\lambda, t) = 0$, where
$$R(\lambda, t) := -F_L(\lambda, t) + r(\lambda, t)^a F_R(\lambda, t) + \lambda |y_L(\lambda, t)|^a. \tag{15}$$

Set $\lambda = L - c t^p$ with $c \in [\frac{1}{2} C, 2 C]$ (inside $I_t$ for small $t > 0$ because $t^p = o(t)$). Then (14) gives
$$y_L = -B t + A c t^p + O(t^2), \qquad y_R = B t + A c t^p + O(t^2).$$
Because $a = p - 1 \in (0, 1)$, we have $t^p / t = t^a$, while $t^2 / t = t = o(t^a)$. Therefore
$$r = \frac{-y_L}{y_R} = \frac{B t - A c t^p + O(t^2)}{B t + A c t^p + O(t^2)} = 1 - \frac{2 A c}{B} t^a + o(t^a), \qquad r^a = 1 - \frac{2 a A c}{B} t^a + o(t^a).$$
Next, because $F_L, F_R$ are $C^\infty$ near $(L, 0)$ by Lemma \ref{lem:derivs} and $S_R(\lambda, t) = S_L(\lambda, -t)$, setting $\alpha := \partial_t F_L(L, 0)$ and $\beta := \partial_\lambda F_L(L, 0) = \partial_\lambda F_R(L, 0)$ gives
$$F_L(L - c t^p, t) = F + \alpha t - \beta c t^p + O(t^2 + t^{2p}), \qquad F_R(L - c t^p, t) = F - \alpha t - \beta c t^p + O(t^2 + t^{2p}).$$
The linear $t$ terms contribute $-2\alpha t = o(t^a)$ (since $a < 1$), the common $-\beta c t^p$ terms cancel in $F_R - F_L$, and $|y_L|^a = (B t + O(t^p))^a = B^a t^a(1 + O(t^a))$ gives $\lambda |y_L|^a = L B^a t^a + o(t^a)$. Substituting these expansions into (15) yields, uniformly for $c \in [\frac{1}{2} C, 2 C]$,
$$\frac{R(L - c t^p, t)}{t^a} = L B^a - \frac{2 a F A}{B} c + O(t^{1-a} + t^a), \qquad t \to 0^+. \tag{16}$$

At $c = C = L B^p / (2 a F A)$ (using $B^p / B = B^a$), the leading expression vanishes identically. For any $\delta \in (0, C/2)$, (16) gives $R(L - (C - \delta) t^p, t) > 0$ and $R(L - (C + \delta) t^p, t) < 0$ for all sufficiently small $t > 0$. By continuity, there exists $\lambda_*(t) = L - (C + o(1)) t^p \in I_t$ solving $R(\lambda_*(t), t) = 0$. To prove uniqueness across the entire matching interval $I_t$, set $x(\lambda, t) := -y_L(\lambda, t) > 0$ and $z(\lambda, t) := y_R(\lambda, t) > 0$ on $I_t$, and define the rescaled residual
$$H(\lambda, t) := \frac{R(\lambda, t)}{x(\lambda, t)^a} = -\frac{F_L(\lambda, t)}{x(\lambda, t)^a} + \frac{F_R(\lambda, t)}{z(\lambda, t)^a} + \lambda.$$
By Lemma \ref{lem:derivs}, on $I_t$ for small $t > 0$ we have $0 < x, z = O(t)$, $\partial_\lambda x > A/2$, $-\partial_\lambda z > A/2$, $F_L, F_R > F/2$, and $|\partial_\lambda F_L|, |\partial_\lambda F_R| \le M$. Writing primes for $\partial_\lambda$,
$$\partial_\lambda H(\lambda, t) = 1 + \frac{a F_L x' - F_L' x}{x^{a+1}} + \frac{F_R' z - a F_R z'}{z^{a+1}} > 1$$
uniformly on $I_t$ for sufficiently small $t > 0$, because $a F_L x' > \frac{1}{4} a F A > |F_L' x|$ and $-a F_R z' > \frac{1}{4} a F A > |F_R' z|$. Because $x^a > 0$ on $I_t$, $R(\cdot, t)$ has the same signs and zeros as $H(\cdot, t)$, so $R(\cdot, t)$ crosses zero at most once on $I_t$ (from negative to positive), and $\lambda_*(t) = L - (C + o(1)) t^p$ is the unique root of $R(\cdot, t)$ on all of $I_t$.

## Step 3: Two-piece nodal plane and identification of $\lambda_{2,p}(V^{(t)})$ {#sec.nodal}

The eigenfunction $u^{(t)}$ at $\lambda_*(t)$ has $u_{-m}^{(t)}, \dots, u_{-1}^{(t)} > 0$ and $u_0^{(t)}, \dots, u_m^{(t)} < 0$, with exactly one sign change across the edge $(-1, 0)$. We prove that its two-piece nodal plane provides an upper bound on $\lambda_{2,p}(V)$, and then identify $\lambda_{2,p}(V) = \lambda_*(t)$.

```{=latex}
\begin{lemma}[Two-piece nodal plane upper bound]\label{lem:nodal}
```

Let $u \in \mathbb R^{2m+1}$ be any eigenfunction of (4) at level $\lambda$ with $u_{-m}, \dots, u_{-1} > 0$ and $u_0, \dots, u_m < 0$. Define the disjoint sign pieces $u^+ := (u_{-m}, \dots, u_{-1}, 0, \dots, 0)$ and $u^- := (0, \dots, 0, u_0, \dots, u_m)$. Then for every $(c_1, c_2) \in \mathbb R^2 \setminus \{(0, 0)\}$,
$$J_p(c_1 u^+ + c_2 u^-; V) \le \lambda, \tag{17}$$
and consequently $\lambda_{2,p}(V) \le \lambda$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.nodal
label: PROVED
-->

*Proof of Lemma \ref{lem:nodal}.* Set $M_+ := u_{-1} > 0$, $M_- := -u_0 > 0$, and $D := M_+ + M_- = u_{-1} - u_0 > 0$. On the crossing edge $(-1, 0)$, the linear combination $v = c_1 u^+ + c_2 u^-$ has difference $v_0 - v_{-1} = c_2 u_0 - c_1 u_{-1} = -(c_1 M_+ + c_2 M_-)$, which we rewrite as a convex combination with weights $w_+ := M_+ / D$ and $w_- := M_- / D$:
$$c_1 M_+ + c_2 M_- = w_+ (D c_1) + w_- (D c_2), \qquad w_+ + w_- = 1.$$
By convexity of $x \mapsto |x|^p$ on $\mathbb R$ for $p > 1$,
$$|v_0 - v_{-1}|^p \le w_+ |D c_1|^p + w_- |D c_2|^p = M_+ D^{p-1} |c_1|^p + M_- D^{p-1} |c_2|^p. \tag{18}$$
Notice that $D^{p-1} = (u_{-1} - u_0)^a = \phi_p(u_{-1} - u_0)$. Now multiply the KKT equation (4) at each vertex $j \in \{-m, \dots, -1\}$ by $u_j$ and sum over $j < 0$. Using $u_j \phi_p(u_j) = |u_j|^p$ and telescoping interior edges via $(u_j - u_{j-1})\phi_p(u_j - u_{j-1}) = |u_j - u_{j-1}|^p$, only the boundary crossing flux $u_{-1} \phi_p(u_{-1} - u_0) = M_+ D^{p-1}$ remains:
$$\sum_{j=-m}^{-2} |u_{j+1} - u_j|^p + M_+ D^{p-1} + \sum_{j=-m}^{-1} V_j |u_j|^p = \lambda \sum_{j=-m}^{-1} |u_j|^p.$$
Multiplying by $|c_1|^p$ and applying the exact same identity on $j \in \{0, \dots, m\}$ (where $u_0 \phi_p(u_0 - u_{-1}) = (-M_-)(-D^{p-1}) = M_- D^{p-1}$) multiplied by $|c_2|^p$, then summing and combining with (18), we obtain
$$\sum_{j=-m}^{m-1} |v_{j+1} - v_j|^p + \sum_{j=-m}^m V_j |v_j|^p \le \lambda \sum_{j=-m}^m |v_j|^p,$$
proving (17). Since $\mathrm{span}\{u^+, u^-\} \cap S_p$ is an odd homeomorphic image of $S^1$, it has genus $2$, so $\lambda_{2,p}(V) \le \lambda$. $\square$

To complete the asymptotic equality $\lambda_{2,p}(V^{(t)}) = \lambda_*(t) + m t$, observe that by (3) the variational perturbation satisfies $|\lambda_{k,p}(t j) - \lambda_{k,p}(0)| \le m t$ for all $k$. By Lemma \ref{lem:simple}, $\lambda_{2,p}(0) = L < \lambda_{3,p}(0)$, so for small $t > 0$ we have $(\lambda_{2,p}(t j), t) \in U$. Apply Theorems 3.7 and 3.8 of Deidda, Putti, and Tudisco [DPT22] directly to the **constructed** eigenpair $(\lambda_*(t), u^{(t)})$: Theorem 3.7 places every eigenvalue of the discrete $p$-Laplacian on a tree in the Krasnosel'skii variational list, and because $u^{(t)}$ is strictly nonvanishing at every vertex with $u_j^{(t)} > 0$ for $j \le -1$ and $u_j^{(t)} < 0$ for $j \ge 0$ (nodal domain count $2$, one sign change across $(-1, 0)$), Theorem 3.8 identifies $\lambda_*(t) = \lambda_{2,p}(t j)$ directly. Moreover, since any second eigenfunction $v^{(t)} \in S_p$ oriented with $v_{-m}^{(t)} > 0$ converges uniformly to $+w / \|w\|_p$ as $t \to 0^+$ (by compactness of $S_p$ and recurrence uniqueness of $w$ in Lemma \ref{lem:simple}) and cannot vanish at $j = 0$ once $y_R - y_L > 0$, $\lambda_*(t) = L - C t^p + o(t^p)$ is the unique second eigenvalue for all small $t > 0$.

## Step 4: Ground-state floor via Young's inequality {#sec.floor}

It remains to show that $\lambda_{1,p}(t j)$ drops by at most $O(t^q)$ with $q = p/(p-1) > p$.

```{=latex}
\begin{lemma}[Ground-state energy floor]\label{lem:floor}
```

For every $m \ge 1$, $1 < p < 2$, and $t > 0$, the ground-state eigenvalue of $V_j = t j$ on $P_{2m+1}$ satisfies
$$-C_{m,p} t^q \le \lambda_{1,p}(t j) \le 0, \qquad q = \frac{p}{p - 1} > p, \tag{19}$$
for a constant $C_{m,p} > 0$ depending only on $m$ and $p$ (with $C_{1, 3/2} = 1$, i.e. $\lambda_{1, 3/2}(t j) \ge -t^3$ on $P_3$).

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.floor
label: PROVED
-->

*Proof of Lemma \ref{lem:floor}.* Testing the constant vector $u \equiv 1$ in (2) gives $\sum_{j=-m}^m t j = 0$, so $\lambda_{1,p}(t j) \le 0$. For the lower bound, let $u \in \mathbb R^{2m+1} \setminus \{0\}$ be arbitrary and normalize by $\max_j |u_j| = 1$ (by homogeneity of $J_p$). Because $\sum_{j=-m}^m t j |u_0|^p = 0$ by oddness of $j$, we may subtract $|u_0|^p$ inside the tilt sum:
$$\left|\sum_{j=-m}^m t j |u_j|^p\right| = t \left|\sum_{j=-m}^m j \big(|u_j|^p - |u_0|^p\big)\right| \le t \sum_{j=-m}^m |j|\, \big||u_j|^p - |u_0|^p\big|.$$
On $[0, 1]$, the map $x \mapsto x^p$ has Lipschitz constant $p$, so $||u_j|^p - |u_0|^p| \le p ||u_j| - |u_0|| \le p |u_j - u_0|$. By the triangle inequality, $|u_j - u_0| \le \sum_{e=-m}^{m-1} |u_{e+1} - u_e|$ for every $j$. Writing $S_1 := \sum_{j=-m}^m |j| = m(m + 1)$ and $D_e := |u_{e+1} - u_e|$, we obtain
$$\left|\sum_{j=-m}^m t j |u_j|^p\right| \le p S_1 t \sum_{e=-m}^{m-1} D_e.$$
By Young's inequality $X Y \le \frac{1}{p} X^p + \frac{1}{q} Y^q$ applied edgewise with $X = D_e$ and $Y = p S_1 t$,
$$p S_1 t\, D_e \le D_e^p + \frac{p - 1}{p} (p S_1 t)^q = D_e^p + C'_{m,p} t^q.$$
Summing over the $2m$ edges cancels $\sum_e D_e^p$ against the kinetic energy $\sum_e |u_{e+1} - u_e|^p$, leaving numerator at least $-2 m C'_{m,p} t^q$. Because $\max_j |u_j| = 1$, the denominator satisfies $\sum_{j=-m}^m |u_j|^p \ge 1$, so $J_p(u; t j) \ge -C_{m,p} t^q$ with $C_{m,p} := 2 m C'_{m,p}$. For $m = 1$, $p = 3/2$, $q = 3$, using $||u_j|^{3/2} - |u_0|^{3/2}| \le \frac{3}{2}|u_j - u_0|$ directly with $|u_{-1} - u_0| = D_{-1}$ and $|u_1 - u_0| = D_0$ sharpens each edge to $D_e^{3/2} - \frac{3}{2} t D_e = D_e^{3/2} - \frac{3}{2} t D_e + \frac{1}{2} t^3 - \frac{1}{2} t^3 = (\sqrt{D_e} - t)^2 (\sqrt{D_e} + t/2) - \frac{1}{2} t^3 \ge -\frac{1}{2} t^3$, yielding $-t^3$ across the two edges. $\square$

*Proof of Theorem \ref{thm:main}.* Since $1 < p < 2$, we have $q = p/(p - 1) > p$. Combining $\lambda_{2,p}(V^{(t)}) = m t + L - C t^p + o(t^p)$ from Steps 1 to 3 with $m t - C_{m,p} t^q \le \lambda_{1,p}(V^{(t)}) \le m t$ from Lemma \ref{lem:floor} gives $\mathrm{gap}(t) = L - C t^p + o(t^p)$ as $t \to 0^+$. Finally, adding $t^2 j^2$ gives a strictly discrete-convex potential $\widetilde{V}_j^{(t)} = t(j + m) + t^2 j^2$ with second differences $2 t^2 > 0$. Since $0 \le t^2 j^2 \le m^2 t^2$, each variational eigenvalue changes by at most $m^2 t^2$, so the gap changes by at most $2 m^2 t^2 = o(t^p)$ (because $p < 2$). Hence $\mathrm{gap}(\widetilde{V}^{(t)}) = L - C t^p + o(t^p) < L$ for all sufficiently small $t > 0$. $\square$

# Certified 3-vertex witness and formalization {#sec.witness}

We now prove Theorem \ref{thm:witness} directly for $P_3$ ($m = 1$, $p = 3/2$, $t = 10^{-4}$, $\epsilon = 10^{-6}$), paired with our Lean 4 formalization and C99 interval certifier without transcendental math library calls.

*Proof of Theorem \ref{thm:witness}.* For $\lambda \in [1 - 2\epsilon, 1 - \epsilon]$, we have $\lambda + t \ge 1 + 9.8 \cdot 10^{-5} > 1$ and $0 < \lambda - t \le 1 - 1.01 \cdot 10^{-4} < 1$, so $U(\lambda) := (\lambda + t)^2 - 1 > 0$, $W(\lambda) := 1 - (\lambda - t)^2 > 0$, and $\lambda - t > 0$ hold across the closed interval. Hence $R(\lambda)$ in (8) is continuous on $[1 - 2\epsilon, 1 - \epsilon]$. At the left endpoint $\lambda_L = 1 - 2\epsilon$, $\sqrt{U(\lambda_L)} < 1.401 \cdot 10^{-2}$ and $\sqrt{U(\lambda_L)/W(\lambda_L)} < 0.981$, giving $R(\lambda_L) < -0.00518 < -1/200$. At the right endpoint $\lambda_R = 1 - \epsilon$, $\sqrt{U(\lambda_R)} > 1.407 \cdot 10^{-2}$ and $\sqrt{U(\lambda_R)/W(\lambda_R)} > 0.99$, giving $R(\lambda_R) > +0.00387 > 3/1000$. By the Intermediate Value Theorem there exists a root $\lambda_2^* \in (1 - 2\epsilon, 1 - \epsilon)$. Moreover, writing $R(\lambda) = (\lambda + t)\big(\frac{\lambda - t}{\lambda + t}\sqrt{U(\lambda)/W(\lambda)} + \frac{\lambda}{\lambda + t}\sqrt{U(\lambda)} - 1\big)$, every factor $\frac{\lambda - t}{\lambda + t} > 0$, $\sqrt{U(\lambda)/W(\lambda)} > 0$, $\frac{\lambda}{\lambda + t} > 0$, and $\sqrt{U(\lambda)} > 0$ is strictly increasing on $[1 - 2\epsilon, 1 - \epsilon]$ while $\lambda + t > 0$ is positive and increasing, so any sign change is unique on $[1 - 2\epsilon, 1 - \epsilon]$.

At $\lambda = \lambda_2^*$, define $u^* := (u_{-1}^*, u_0^*, u_1^*) = (1, -U, -U/W)$ with $U = U(\lambda_2^*) > 0$ and $W = W(\lambda_2^*) > 0$. Then $u_{-1}^* - u_0^* = 1 + U = (\lambda_2^* + t)^2 > 0$ and $u_0^* - u_1^* = U d^2 / W > 0$ (where $d = \lambda_2^* - t > 0$). Substituting into (4) for $\phi_{3/2}(x) = \mathrm{sign}(x)\sqrt{|x|}$: at $j = -1$, $\phi_{3/2}(1 + U) + (-t - \lambda_2^*)\phi_{3/2}(1) = (\lambda_2^* + t) - (\lambda_2^* + t) = 0$; at $j = 1$, $\phi_{3/2}(-U d^2 / W) + (t - \lambda_2^*)\phi_{3/2}(-U/W) = -d\sqrt{U/W} + d\sqrt{U/W} = 0$; and at $j = 0$, $\phi_{3/2}(-(1 + U)) + \phi_{3/2}(U d^2 / W) - \lambda_2^* \phi_{3/2}(-U) = R(\lambda_2^*) = 0$. Since $u_{-1}^* = 1 > 0$ and $u_0^* < 0$, $u_1^* < 0$ (two nodal domains and one sign change, with $\lambda_{2,3/2}(V) \le \lambda_2^*$ from Lemma \ref{lem:nodal} via Krasnosel'skii minimax on the two-piece plane), Theorems 3.7 and 3.8 of [DPT22] identify $\lambda_{2,3/2}(V) = \lambda_2^* \in (1 - 2\epsilon, 1 - \epsilon)$. Lemma \ref{lem:floor} gives $\lambda_{1,3/2}(V) \ge -t^3 = -10^{-12}$, so $\mathrm{gap}(t) \le \lambda_2^* + t^3 < 1 - \epsilon + t^3 < 1$. $\square$

Figure \ref{fig:p3witness} illustrates the zero crossing of the center residual $R(\lambda)$ inside $[1 - 2\epsilon, 1 - \epsilon]$ alongside the asymmetric nodal shift $u_0 = -U < 0$ induced by a linear tilt on $P_3$.

![Left: center shooting residual $R(\lambda)$ on $P_3$ ($p = 3/2, t = 10^{-4}, \epsilon = 10^{-6}$) crossing zero at $\lambda_2^* \approx 1 - 1.399 \times 10^{-6}$ between the certified endpoint bounds $-1/200$ and $+3/1000$. Right: free mode ($t = 0$, $u_0 = 0$) versus tilted mode ($t = 0.05$ for visual clarity), showing the inward nodal shift $u_0 < 0$.\label{fig:p3witness}](figures/fig1_p3_witness.png){width=96%}

<!-- audio-description
Figure 1 has two side-by-side panels. The left panel plots the center residual R(lambda) times 10^3 against (lambda - 1) times 10^6 over the shaded bracket [-2.0, -1.0]. The blue curve rises linearly from -5.95 at -2.0 to +3.97 at -1.0, crossing zero at the green dot lambda_2^* near -1.399, strictly inside the orange square certified bounds (-5.0 and +3.0). The right panel plots eigenfunction amplitude u_j at vertices j = -1, 0, +1. The dashed grey free mode passes through (0, 0), whereas the solid orange tilted mode (t = 0.05) dips below zero at vertex 0 with an annotated arrow marking the nodal shift u_0 = -U < 0.
-->

Figure \ref{fig:p3witness} confirms the two essential geometric features of Theorem \ref{thm:witness}: the center shooting residual crosses zero monotonically inside the rational bracket, and the tilted eigenmode breaks reflection symmetry by moving its central amplitude strictly negative.

## Lean 4 formalization and C99 interval certificate {#sec.lean}

The Lean 4 project in `lean/` (Mathlib v4.36.0) specifies nine core witness statements in the 91-line statement boundary `lean/Challenge.lean` (`shot_signs`, `center_continuous`, `center_bracket`, `shot_exists`, `glue_three`, `free_center_plane`, `nodal_plane_le`, `tilt_floor`, `gap_lt_free` with explicit `sorry` placeholders), proves them with zero `sorry` in the compiled library `DiscreteOddPathGap` (`DiscreteOddPathGap.Defs`, `DiscreteOddPathGap.Bracket`, and `DiscreteOddPathGap.Mechanism`), queries their axioms via `AxiomsCheck.lean` (returning only `[propext, Classical.choice, Quot.sound]`), and replays all three theorem-defining modules through `lake env leanchecker` plus signature matching via `lean-challenge-check`. Specifically, the library formalizes the signed shooting bracket, KKT residual cancellation at a zero of $R$, and the explicit quotient inequalities for the two-piece plane and ground-state floor (while root uniqueness on $[1 - 2\epsilon, 1 - \epsilon]$, the genus-minimax definitions and free minimax equality, the spectral identification of Theorem \ref{thm:witness} via [DPT22], and Theorem \ref{thm:main} for general $m \ge 1$ and $1 < p < 2$ are proved in prose in Sections \ref{sec.free} to \ref{sec.witness}).

As an independent numerical witness, `code/certify_p3.c` implements directed-rounding IEEE-754 binary64 interval arithmetic (`fesetround(FE_DOWNWARD)` / `FE_UPWARD` checked on every switch) with no transcendental `math.h` calls (computing square roots via verified outward-rounded bisection, and linking `-lm` only for `fenv.h` rounding control), compiled with GCC under `-std=c99 -O0/-O2 -frounding-math -ftrapping-math -ffp-contract=off -mno-fma -fno-builtin`. It produces zero FMA instructions, yields byte-identical SHA-256 outputs across `-O0`, `-O2`, and `-fsanitize=undefined,address` on both GCC 15.2 and GCC 13.3, certifies the endpoint bracket, root enclosure $\lambda_2^* \in [0.999998600959229, 0.999998600959231]$ (`[0x1.ffffd10e54cf6p-1, 0x1.ffffd10e54cfep-1]`), $0 \in \mathrm{KKT}_i$ ($i \in \{0, 1, 2\}$), and the derived gap upper bound below $1$ (and checks 128 nodal-plane Rayleigh quotient samples to tolerance), and passes its `--selftest` suite asserting a passing unsabotaged control and four failing sabotaged mutants.

# High-precision verification across odd paths {#sec.numerics}

To confirm Theorem \ref{thm:main} across multiple odd path sizes and subquadratic exponents, `code/verify_odd_paths.py` solves the half-path shooting and center matching equations in 50-digit `mpmath` arithmetic across all nine pairs $(m, p) \in \{1, 2, 3\} \times \{1.25, 1.50, 1.75\}$, for both the linear tilt $V_j^{(t)}$ and the strictly convex perturbation $\widetilde{V}_j^{(t)} = t(j + m) + t^2 j^2$. Table \ref{tab:numerics} summarizes the exact predictions and numerical convergence.

| Path | $p$ | Free $L$ | Predicted $C$ | $C_{\mathrm{num}}(t)$ | $C_{\mathrm{num}}(t/4)$ | Strictly convex $\Delta^*$ |
|:---|:---:|---:|---:|---:|---:|---:|
| $P_3$ | $1.25$ | $1.000000$ | $2.828427$ | $2.825065$ | $2.826747$ | $-5.024 \times 10^{-9}$ |
| $P_3$ | $1.50$ | $1.000000$ | $1.414214$ | $1.399040$ | $1.406670$ | $-1.396 \times 10^{-6}$ |
| $P_3$ | $1.75$ | $1.000000$ | $0.827204$ | $0.708217$ | $0.743675$ | $-6.749 \times 10^{-8}$ |
| $P_5$ | $1.25$ | $0.496095$ | $2.843292$ | $2.841754$ | $2.842532$ | $-5.053 \times 10^{-9}$ |
| $P_5$ | $1.50$ | $0.468990$ | $2.086146$ | $2.014081$ | $2.050167$ | $-2.006 \times 10^{-6}$ |
| $P_5$ | $1.75$ | $0.427607$ | $1.952957$ | $1.311396$ | $1.505871$ | $-1.212 \times 10^{-7}$ |
| $P_7$ | $1.25$ | $0.322500$ | $3.130667$ | $3.129444$ | $3.130081$ | $-5.565 \times 10^{-9}$ |
| $P_7$ | $1.50$ | $0.284735$ | $2.975613$ | $2.768821$ | $2.872304$ | $-2.754 \times 10^{-6}$ |
| $P_7$ | $1.75$ | $0.240376$ | $3.729954$ | $1.678865$ | $2.311146$ | $-1.479 \times 10^{-7}$ |

: Asymptotic coefficient convergence $C_{\mathrm{num}}(t) := (L - \mathrm{gap}(t))/t^p \to C$ across $P_3, P_5, P_7$ and $p \in \{1.25, 1.50, 1.75\}$. Base slope $t = 10^{-7}$ for $p = 1.25$ and $t = 10^{-4}$ for $p \in \{1.50, 1.75\}$. $\Delta^* := \mathrm{gap}(\widetilde{V}^{(t)}) - L < 0$ records the gap difference for the strictly discrete-convex potential $\widetilde{V}_j^{(t)} = t(j+m) + t^2 j^2$.\label{tab:numerics}

As $p$ increases toward $2$, the exponent $a = p - 1$ approaches $1$, so the subleading $O(t^{1-a}) = O(t^{2-p})$ relative error term decays slowly in $t$ (whereas the $O(t^a)$ term decays faster), explaining why $C_{\mathrm{num}}(t)$ at $t = 10^{-4}$ is closer to $C$ at $p = 1.50$ than at $p = 1.75$, while increasing cleanly toward $C$ when comparing $t$ and $t/4$ in every tested case. Figure \ref{fig:gapscaling} displays both the power-law scaling $L - \mathrm{gap}(t) \sim C t^p$ and the convergence $C_{\mathrm{num}}(t)/C \to 1$ as $t \to 0^+$.

![Left: log-log scaling of $L - \mathrm{gap}(t)$ against $t$ (markers) compared with the asymptotic prediction $C t^p$ (lines) for $P_3, P_5, P_7$. Right: normalized prefactor $C_{\mathrm{num}}(t)/C$ approaching $1$ as $t \to 0^+$ at $p = 1.50$.\label{fig:gapscaling}](figures/fig2_gap_scaling.png){width=96%}

<!-- audio-description
Figure 2 has two side-by-side panels. The left panel shows a log-log plot of gap loss L - gap(t) versus tilt slope t from 10^-6 to 6.3e-4. The four sets of markers (P3 at p=1.25, P3 at p=1.50, P5 at p=1.50, and P7 at p=1.75) align closely with the straight theoretical lines C t^p, with preasymptotic bending visible at the right end for P7, p=1.75. The right panel shows the normalized coefficient C_num(t)/C versus t on a semi-log scale for p = 1.50 on P3, P5, and P7; all three curves rise smoothly from below and approach the horizontal dotted line at 1.0 as t decreases to 10^-6.
-->

Figure \ref{fig:gapscaling} confirms both aspects of the linear-tilt asymptotic law across path lengths and exponents: the log-log slopes match the predicted subquadratic power law as the tilt amplitude decreases, and the empirical ratios approach their theoretical limit from below across every tested odd path.

Specifically, all nine tested pairs in Table \ref{tab:numerics} confirm negative gap difference $\mathrm{gap}(\widetilde{V}^{(t)}) - L < 0$ even with the strictly discrete-convex quadratic perturbation $+t^2 j^2$, and on $P_3$ at $p = 3/2, t = 10^{-4}$ the 50-digit check yields maximum KKT residual $2.068 \times 10^{-45}$ and $\lambda_1 = -3.333333 \times 10^{-13} > -10^{-12}$.

# Concluding remarks {#sec.concluding}

The fundamental gap comparison for discrete convex potentials fails on every odd path graph as soon as $p$ drops below $2$. Unlike the continuous Dirichlet problem or the linear discrete Laplacian $p = 2$ (where the free second mode on an odd path also vanishes at $j = 0$, but the linear vertex source map $\phi_2(u_0) = u_0$ has finite derivative $1$ at zero), for $1 < p < 2$ the vertex source map $\phi_p(u_0) = \mathrm{sign}(u_0)|u_0|^{p-1}$ has infinite derivative at zero. Under the centered tilt $V_j = t j$ ($t > 0$), $u_0$ shifts off zero by $O(t)$, creating an $O(t)$ unscaled center flux mismatch (and an $O(t^{p-1})$ balance after scaling the right half-mode) that reduces the centered level $\lambda_{2,p}(t j)$ by $C t^p + o(t^p)$, while the centered ground state can drop by at most $O(t^{p/(p-1)}) = o(t^p)$.

## Scope {#sec.scope}

Theorem \ref{thm:main} holds for every fixed odd path $P_{2m+1}$ ($m \ge 1$) and every fixed exponent $1 < p < 2$ in the small-tilt regime $t \to 0^+$. Even path graphs $P_{2m}$ have no central nodal vertex in the free second eigenfunction (the sign change crosses the central edge rather than sitting on a vertex), and exponents $p \ge 2$ have $q = p/(p-1) \le p$; both cases lie outside the scope of this proof.

# Code and data {#sec.code}

This archive contains the Lean 4 project in `lean/`, the verification and figure scripts plus the C99 interval certifier in `code/`, archived outputs and checksums in `results/` and the figures in `figures/`, together with a companion introduction in `intro/`. Running `make check` executes the pure-Python checks and C99 `-O0 == -O2 == UBSan` build with sabotage tests, `make figures` redraws the figures, and `make lean` builds and checks the Lean 4 development. The code and data are archived at https://github.com/mik-tf/discrete-odd-path-plaplacian-gap-loss (DOI: 10.5281/zenodo.25840099).

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Michael Jarret and Stephen P. Jordan, whose proof of the linear discrete convex fundamental gap bound in *The Fundamental Gap for a Class of Schrödinger Operators on Path and Hypercube Graphs* [JJ14], and to Piero Deidda, Mario Putti, and Francesco Tudisco, whose variational nodal analysis in *Nodal Domain Count for the Generalized Graph $p$-Laplacian* [DPT22], led us to examine the subquadratic nodal-vertex mechanism on odd path graphs.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google), ChatGPT (OpenAI), Grok (xAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search and drafting.

# References {#sec.refs .unnumbered}

- **[AC11]** B. Andrews, J. Clutterbuck, *Proof of the fundamental gap conjecture*, J. Amer. Math. Soc. **24** (2011), no. 3, 899-916, doi:10.1090/S0894-0347-2011-00699-1.
- **[BH09]** T. Bühler, M. Hein, *Spectral clustering based on the graph $p$-Laplacian*, in *Proc. 26th Annual International Conference on Machine Learning (ICML 2009)*, ACM, 2009, 81-88, doi:10.1145/1553374.1553385.
- **[DPT22]** P. Deidda, M. Putti, F. Tudisco, *Nodal domain count for the generalized graph $p$-Laplacian*, Appl. Comput. Harmon. Anal. **64** (2023), 1-32, doi:10.1016/j.acha.2022.12.003, arXiv:2201.01248.
- **[JJ14]** M. Jarret, S. P. Jordan, *The fundamental gap for a class of Schrödinger operators on path and hypercube graphs*, arXiv:1403.1473 (2014).
- **[Kra64]** M. A. Krasnosel'skii, *Topological Methods in the Theory of Nonlinear Integral Equations*, Pergamon Press, New York, 1964.
- **[Lav94]** R. B. Lavine, *The eigenvalue gap for one-dimensional convex potentials*, Proc. Amer. Math. Soc. **121** (1994), no. 3, 815-821, doi:10.1090/S0002-9939-1994-1185270-4.
- **[SWYY85]** I. M. Singer, B. Wong, S.-T. Yau, S. S.-T. Yau, *An estimate of the gap of the first two eigenvalues in the Schrödinger operator*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) **12** (1985), no. 2, 319-333.
- **[TH18]** F. Tudisco, M. Hein, *A nodal domain theorem and a higher-order Cheeger inequality for the graph $p$-Laplacian*, J. Spectr. Theory **8** (2018), no. 3, 883-908, doi:10.4171/JST/216.
