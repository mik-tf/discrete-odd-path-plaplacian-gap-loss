import Mathlib

/-!
# Certified 3-Vertex Witness for Subquadratic Fundamental Gap Loss (p = 3/2)

Compact statement boundary for the explicit 3-vertex path graph counterexample at
`p = 3/2`, `t = 10^{-4}`, `e = 10^{-6}`.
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

theorem shot_signs :
    ∀ l ∈ Set.Icc (1 - 2 * e_val) (1 - e_val),
      0 < (l + t_val) ^ 2 - 1 ∧ 0 < 1 - (l - t_val) ^ 2 ∧ 0 < l - t_val := by
  sorry

theorem center_continuous :
    ContinuousOn R_p3 (Set.Icc (1 - 2 * e_val) (1 - e_val)) := by
  sorry

theorem center_bracket :
    R_p3 (1 - 2 * e_val) < -(1 / 200) ∧ (3 / 1000) < R_p3 (1 - e_val) := by
  sorry

theorem shot_exists :
    ∃ l ∈ Set.Ioo (1 - 2 * e_val) (1 - e_val), R_p3 l = 0 := by
  sorry

theorem glue_three (l : ℝ) (hl : l ∈ Set.Ioo (1 - 2 * e_val) (1 - e_val))
    (hR : R_p3 l = 0) :
    phi32 (shot_u l 0 - shot_u l 1) + (-t_val - l) * phi32 (shot_u l 0) = 0 ∧
      phi32 (shot_u l 1 - shot_u l 0) + phi32 (shot_u l 1 - shot_u l 2) +
        (0 - l) * phi32 (shot_u l 1) = 0 ∧
      phi32 (shot_u l 2 - shot_u l 1) + (t_val - l) * phi32 (shot_u l 2) = 0 ∧
      (0 < shot_u l 0 ∧ shot_u l 1 < 0 ∧ shot_u l 2 < 0) := by
  sorry

theorem free_center_plane :
    ∀ x z : ℝ, (x, z) ≠ (0, 0) →
      (|0 - x| ^ (3 / 2 : ℝ) + |z - 0| ^ (3 / 2 : ℝ)) /
        (|x| ^ (3 / 2 : ℝ) + |0| ^ (3 / 2 : ℝ) + |z| ^ (3 / 2 : ℝ)) = 1 := by
  sorry

theorem nodal_plane_le (l : ℝ) (hl : l ∈ Set.Ioo (1 - 2 * e_val) (1 - e_val))
    (hR : R_p3 l = 0) :
    ∀ c1 c2 : ℝ,
      rayleigh_num ![c1, c2 * shot_u l 1, c2 * shot_u l 2] ≤
        l * rayleigh_den ![c1, c2 * shot_u l 1, c2 * shot_u l 2] := by
  sorry

theorem tilt_floor (u : Fin 3 → ℝ) :
    -(t_val ^ 3) * rayleigh_den u ≤ rayleigh_num u := by
  sorry

theorem gap_lt_free :
    ∃ l1 l2 : ℝ,
      -(t_val ^ 3) ≤ l1 ∧
      l2 ≤ 1 - e_val ∧
      (∀ u : Fin 3 → ℝ, l1 * rayleigh_den u ≤ rayleigh_num u) ∧
      (∃ l ∈ Set.Ioo (1 - 2 * e_val) (1 - e_val),
        R_p3 l = 0 ∧ l = l2 ∧
        ∀ c1 c2 : ℝ,
          let u := shot_u l
          rayleigh_num ![c1, c2 * u 1, c2 * u 2] ≤
            l2 * rayleigh_den ![c1, c2 * u 1, c2 * u 2]) ∧
      l2 - l1 < 1 := by
  sorry

end DiscreteOddPathGap
