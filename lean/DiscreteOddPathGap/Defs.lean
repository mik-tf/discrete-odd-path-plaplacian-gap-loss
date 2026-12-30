import Mathlib

/-!
# Shared Definitions for the Certified 3-Vertex Witness

Exact definitions shared with `Challenge.lean`.
-/

namespace DiscreteOddPathGap

noncomputable def t_val : ℝ := 1 / 10000

noncomputable def e_val : ℝ := 1 / 1000000

noncomputable def phi32 (x : ℝ) : ℝ :=
  if 0 ≤ x then Real.sqrt x else -Real.sqrt (-x)

noncomputable def R_p3 (l : ℝ) : ℝ :=
  -(l + t_val) +
    (l - t_val) * Real.sqrt (((l + t_val) ^ 2 - 1) / (1 - (l - t_val) ^ 2)) +
    l * Real.sqrt ((l + t_val) ^ 2 - 1)

noncomputable def shot_u (l : ℝ) : Fin 3 → ℝ :=
  ![1, -((l + t_val) ^ 2 - 1), -(((l + t_val) ^ 2 - 1) / (1 - (l - t_val) ^ 2))]

noncomputable def rayleigh_num (u : Fin 3 → ℝ) : ℝ :=
  |u 1 - u 0| ^ (3 / 2 : ℝ) + |u 2 - u 1| ^ (3 / 2 : ℝ) -
    t_val * |u 0| ^ (3 / 2 : ℝ) + t_val * |u 2| ^ (3 / 2 : ℝ)

noncomputable def rayleigh_den (u : Fin 3 → ℝ) : ℝ :=
  |u 0| ^ (3 / 2 : ℝ) + |u 1| ^ (3 / 2 : ℝ) + |u 2| ^ (3 / 2 : ℝ)

end DiscreteOddPathGap
