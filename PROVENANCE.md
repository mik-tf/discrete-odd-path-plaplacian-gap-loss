# Provenance

Author model family: Gemini (Google)
Referee model family: ChatGPT (OpenAI), Grok (xAI)
Priority auditor model family: ChatGPT (OpenAI)

## Commit log

| Date (UTC) | Commit | Milestone |
|---|---|---|
| 2026-12-30 | 5b2620dc0 | Formulation, proofs of Theorems 1 and 2, Lean 4 project, C99 certifier (no transcendental calls), Python verification, figures, paper and introduction. |
| 2026-12-30 | d65ce42ab | Round 1 referee revisions to Step 2 matching, Lemma 2/4 signs, C99 directed-rounding verification, Python assertions, boundary scan, and provenance inventory. |
| 2026-12-30 | 7033e815d | Round 2 referee revisions: global quotient `H` uniqueness on `I_t`, direct `[DPT22]` identification of `(lambda_*(t), u^{(t)})`, C99 IEEE-754 exponent/hex bounds, clean PDFs, and host-free receipts. |
| 2026-12-30 | 5ee0ff097 | Round 3 referee and MT-45 writing revisions: fix `v_0 / v_m` and `beta c t^p` flux expansion in Step 2, rename witness `W` vs potential `V`, credit `[Lav94]`, fix `LICENSE-paper.md`, `-I` standalone `verify_odd_paths.py`, and PDF build log. |
| 2026-12-30 | Round 4 | Closing companion shooting formula (`y_L, y_R`), Lean/C99 sentence split, `SHA256SUMS` alignment with staged public tree, and closing `paper-part-a-gate`. |

## Authorship

- Idea and mathematical direction: Michaël Perreault.
- AI assistance: disclosed in the paper's `Use of AI` section using canonical product-family names (`Gemini (Google)`, `ChatGPT (OpenAI)`, `Grok (xAI)`, `Qwen (Alibaba)`), checked by independent cross-family referees.

## Unformalized-Prose Lemma Inventory

| Lemma / Result | Status (new or cited) | Why not in Lean/C99 | Checked by independent referee family |
|---|---|---|---|
| Lemma 1 (Free half-path ground state, odd extension, and minimax `lambda_2(0) = L`) | new | General path length `m >= 1` and Krasnosel'skii genus minimax over `S_p` | ChatGPT (OpenAI) |
| Lemma 2 (Recurrence uniqueness and spectral simplicity) | new (uses cited [Kra64]) | General `m >= 1` and genus multiplicity on smooth Euclidean sphere pullback | ChatGPT (OpenAI) |
| Lemma 3 (Half-path shooting `C^inf` implicit derivatives) | new | Multivariable differentiation and summation by parts for general `m >= 1`, `1 < p < 2` | ChatGPT (OpenAI) |
| Step 2 two-sided matching and global uniqueness via `H = R / (-y_L)^a` | new | Uniform neighborhood matching and `partial_lambda H > 1` across `I_t` | ChatGPT (OpenAI) |
| Lemma 4 (Two-piece nodal plane upper bound, general `m, p`) | new | General `m >= 1`, `1 < p < 2` (`m = 1, p = 3/2` case `nodal_plane_le` is formalized in Lean 4) | ChatGPT (OpenAI) |
| Variational identification of `lambda_{2,p}(V^{(t)})` (Step 3 and Theorem 2) | new / cited [DPT22] | Application of [DPT22] Theorems 3.7 and 3.8 directly to `(lambda_*(t), u^{(t)})` and positive-oriented convergence `v^{(t)} -> w/||w||_p` | ChatGPT (OpenAI) |
| Lemma 5 (Young's inequality ground-state floor and `+ t^2 j^2` perturbation) | new | General `m >= 1`, `1 < p < 2` (`m = 1, p = 3/2` case `tilt_floor` is formalized in Lean 4) | ChatGPT (OpenAI) |
| Theorem 2 root uniqueness of `R_p3` on `[1 - 2e, 1 - e]` and genus minimax bridge | new | Monotonicity of `R_p3 / (l + t)` and linking `gap_lt_free` (`l1 = -t^3`, `l2` root) to `lambda_2 - lambda_1` | ChatGPT (OpenAI) |

## Cross-Family Adversarial Priority Audit

- Auditor model family: ChatGPT (OpenAI) (pre-draft discovery audit; Round 1 and Round 2 referees did not re-run a standalone priority search)
- Adjacent works audited (proof bodies and intermediate estimates checked): [JJ14] (`arXiv:1403.1473`, Theorem 4 and eq. (78) discrete convex path gap for `p = 2`), [DPT22] (`arXiv:2201.01248`, Theorems 3.7 and 3.8 variational spectrum and nonvanishing nodal count on trees/forests), [TH18] (`doi:10.4171/JST/216`, graph `p`-Laplacian nodal domains), [AC11] (`doi:10.1090/S0894-0347-2011-00699-1`), and [SWYY85].
- Scope note: The pre-draft priority audit inspected full proof bodies and intermediate estimates of the cited literature, not merely title/abstract keyword searches. In particular, [JJ14] relies on linearity (`p = 2`) and collapses at `1 < p < 2`, while [DPT22] Theorem 3.8 explicitly excludes eigenfunctions vanishing at internal vertices (`w_0 = 0`) on odd paths (while Theorem 3.7 covers all path eigenvalues).
- Verdict: CLEAR (pre-draft priority stage)
