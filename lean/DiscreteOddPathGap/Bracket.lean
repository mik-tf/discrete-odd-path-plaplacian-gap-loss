import DiscreteOddPathGap.Defs

/-!
# Shooting Bracket, Continuity, and Existence of the 1-Sign-Change Root
-/

namespace DiscreteOddPathGap

theorem shot_signs :
    ∀ l ∈ Set.Icc (1 - 2 * e_val) (1 - e_val),
      0 < (l + t_val) ^ 2 - 1 ∧ 0 < 1 - (l - t_val) ^ 2 ∧ 0 < l - t_val := by
  intro l hl
  rcases hl with ⟨hl1, hl2⟩
  unfold t_val e_val at *
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem center_continuous :
    ContinuousOn R_p3 (Set.Icc (1 - 2 * e_val) (1 - e_val)) := by
  unfold R_p3
  have h1 : ContinuousOn (fun l : ℝ => -(l + t_val)) (Set.Icc (1 - 2 * e_val) (1 - e_val)) :=
    (continuous_id.add continuous_const).neg.continuousOn
  have hU : ContinuousOn (fun l : ℝ => (l + t_val) ^ 2 - 1) (Set.Icc (1 - 2 * e_val) (1 - e_val)) :=
    (((continuous_id.add continuous_const).pow 2).sub continuous_const).continuousOn
  have hV : ContinuousOn (fun l : ℝ => 1 - (l - t_val) ^ 2) (Set.Icc (1 - 2 * e_val) (1 - e_val)) :=
    (continuous_const.sub ((continuous_id.sub continuous_const).pow 2)).continuousOn
  have hV0 : ∀ l ∈ Set.Icc (1 - 2 * e_val) (1 - e_val), 1 - (l - t_val) ^ 2 ≠ 0 := by
    intro l hl
    exact ne_of_gt (shot_signs l hl).2.1
  have hUV : ContinuousOn (fun l : ℝ => ((l + t_val) ^ 2 - 1) / (1 - (l - t_val) ^ 2))
      (Set.Icc (1 - 2 * e_val) (1 - e_val)) :=
    hU.div hV hV0
  have h2 : ContinuousOn
      (fun l : ℝ => (l - t_val) * Real.sqrt (((l + t_val) ^ 2 - 1) / (1 - (l - t_val) ^ 2)))
      (Set.Icc (1 - 2 * e_val) (1 - e_val)) :=
    (continuous_id.sub continuous_const).continuousOn.mul hUV.sqrt
  have h3 : ContinuousOn (fun l : ℝ => l * Real.sqrt ((l + t_val) ^ 2 - 1))
      (Set.Icc (1 - 2 * e_val) (1 - e_val)) :=
    continuousOn_id.mul hU.sqrt
  exact (h1.add h2).add h3

theorem center_bracket :
    R_p3 (1 - 2 * e_val) < -(1 / 200) ∧ (3 / 1000) < R_p3 (1 - e_val) := by
  unfold R_p3 t_val e_val
  constructor
  · have hU_ub : Real.sqrt ((1 - 2 * (1 / 1000000 : ℝ) + 1 / 10000) ^ 2 - 1) < 1401 / 100000 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hUV_ub :
        Real.sqrt (((1 - 2 * (1 / 1000000 : ℝ) + 1 / 10000) ^ 2 - 1) /
          (1 - (1 - 2 * (1 / 1000000 : ℝ) - 1 / 10000) ^ 2)) < 981 / 1000 := by
      rw [Real.sqrt_lt' (by norm_num)]
      rw [div_lt_iff₀ (by norm_num)]
      norm_num
    have hd_pos : (0 : ℝ) < 1 - 2 * (1 / 1000000) - 1 / 10000 := by norm_num
    have hl_pos : (0 : ℝ) < 1 - 2 * (1 / 1000000) := by norm_num
    have h1 := mul_lt_mul_of_pos_left hUV_ub hd_pos
    have h2 := mul_lt_mul_of_pos_left hU_ub hl_pos
    linarith
  · have hU_lb : (1407 / 100000 : ℝ) < Real.sqrt ((1 - (1 / 1000000 : ℝ) + 1 / 10000) ^ 2 - 1) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hUV_lb :
        (99 / 100 : ℝ) < Real.sqrt (((1 - (1 / 1000000 : ℝ) + 1 / 10000) ^ 2 - 1) /
          (1 - (1 - (1 / 1000000 : ℝ) - 1 / 10000) ^ 2)) := by
      rw [Real.lt_sqrt (by norm_num)]
      rw [lt_div_iff₀ (by norm_num)]
      norm_num
    have hd_pos : (0 : ℝ) < 1 - (1 / 1000000) - 1 / 10000 := by norm_num
    have hl_pos : (0 : ℝ) < 1 - (1 / 1000000) := by norm_num
    have h1 := mul_lt_mul_of_pos_left hUV_lb hd_pos
    have h2 := mul_lt_mul_of_pos_left hU_lb hl_pos
    linarith

theorem shot_exists :
    ∃ l ∈ Set.Ioo (1 - 2 * e_val) (1 - e_val), R_p3 l = 0 := by
  have hab : 1 - 2 * e_val ≤ 1 - e_val := by
    unfold e_val; norm_num
  have h0 : (0 : ℝ) ∈ Set.Icc (R_p3 (1 - 2 * e_val)) (R_p3 (1 - e_val)) := by
    obtain ⟨hL, hR⟩ := center_bracket
    exact ⟨by linarith, by linarith⟩
  obtain ⟨l, hl_mem, hl_eq⟩ :=
    intermediate_value_Icc hab center_continuous h0
  rcases hl_mem with ⟨hl1, hl2⟩
  obtain ⟨hL, hR⟩ := center_bracket
  have hne1 : l ≠ 1 - 2 * e_val := by
    intro h
    rw [h] at hl_eq
    linarith
  have hne2 : l ≠ 1 - e_val := by
    intro h
    rw [h] at hl_eq
    linarith
  exact ⟨l, ⟨lt_of_le_of_ne hl1 hne1.symm, lt_of_le_of_ne hl2 hne2⟩, hl_eq⟩

end DiscreteOddPathGap
