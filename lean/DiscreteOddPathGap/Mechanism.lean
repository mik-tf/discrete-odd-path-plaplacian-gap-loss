import DiscreteOddPathGap.Bracket

/-!
# KKT Reconstruction, Two-Piece Nodal Plane Bound, Ground-State Floor, and Gap Loss
-/

namespace DiscreteOddPathGap

private lemma rpow_three_halves_eq {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  have hpow : x ^ (3 / 2 : ℝ) = x ^ (1 + 1 / 2 : ℝ) := by norm_num
  rw [hpow, Real.rpow_add' hx (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]

private lemma abs_rpow_three_halves {x : ℝ} :
    |x| ^ (3 / 2 : ℝ) = |x| * Real.sqrt |x| :=
  rpow_three_halves_eq (abs_nonneg x)

private lemma mul_phi32 {x : ℝ} : x * phi32 x = |x| ^ (3 / 2 : ℝ) := by
  unfold phi32
  rw [abs_rpow_three_halves]
  by_cases hx : 0 ≤ x
  · simp [hx, abs_of_nonneg hx]
  · have hxn : x < 0 := lt_of_not_ge hx
    simp [hx, abs_of_neg hxn]

private lemma phi32_nonneg {x : ℝ} (hx : 0 ≤ x) : phi32 x = Real.sqrt x := by
  unfold phi32; simp [hx]

private lemma phi32_neg {x : ℝ} (hx : x < 0) : phi32 x = -Real.sqrt (-x) := by
  unfold phi32; simp [not_le_of_gt hx]

theorem glue_three (l : ℝ) (hl : l ∈ Set.Ioo (1 - 2 * e_val) (1 - e_val))
    (hR : R_p3 l = 0) :
    phi32 (shot_u l 0 - shot_u l 1) + (-t_val - l) * phi32 (shot_u l 0) = 0 ∧
      phi32 (shot_u l 1 - shot_u l 0) + phi32 (shot_u l 1 - shot_u l 2) +
        (0 - l) * phi32 (shot_u l 1) = 0 ∧
      phi32 (shot_u l 2 - shot_u l 1) + (t_val - l) * phi32 (shot_u l 2) = 0 ∧
      (0 < shot_u l 0 ∧ shot_u l 1 < 0 ∧ shot_u l 2 < 0) := by
  have hl_icc : l ∈ Set.Icc (1 - 2 * e_val) (1 - e_val) := ⟨hl.1.le, hl.2.le⟩
  obtain ⟨hU, hV, hd⟩ := shot_signs l hl_icc
  have hb : 0 < l + t_val := by
    unfold t_val at *; linarith
  set b := l + t_val
  set d := l - t_val
  set U := b ^ 2 - 1
  set V := 1 - d ^ 2
  have hu0 : (shot_u l) 0 = 1 := by simp [shot_u]
  have hu1 : (shot_u l) 1 = -U := by simp [shot_u, b, U]
  have hu2 : (shot_u l) 2 = -(U / V) := by simp [shot_u, b, d, U, V]
  have hdiff01 : (shot_u l) 0 - (shot_u l) 1 = b ^ 2 := by
    rw [hu0, hu1]; dsimp [U]; ring
  have hdiff12 : (shot_u l) 1 - (shot_u l) 2 = U * d ^ 2 / V := by
    rw [hu1, hu2]
    have hV0 : V ≠ 0 := ne_of_gt hV
    field_simp [hV0]
    dsimp [V]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdiff01, hu0]
    rw [phi32_nonneg (sq_nonneg b), phi32_nonneg (by norm_num), Real.sqrt_sq hb.le, Real.sqrt_one]
    dsimp [b]; ring
  · have h10 : (shot_u l) 1 - (shot_u l) 0 = -(b ^ 2) := by
      rw [hu0, hu1]; dsimp [U]; ring
    have h10_neg : (shot_u l) 1 - (shot_u l) 0 < 0 := by
      rw [h10]; nlinarith [sq_pos_of_pos hb]
    have h12_pos : 0 ≤ (shot_u l) 1 - (shot_u l) 2 := by
      rw [hdiff12]
      exact div_nonneg (mul_nonneg hU.le (sq_pos_of_pos hd).le) hV.le
    rw [phi32_neg h10_neg, phi32_nonneg h12_pos, phi32_neg (by rw [hu1]; linarith)]
    rw [h10, neg_neg, Real.sqrt_sq hb.le, hdiff12]
    have hsq_d : Real.sqrt (U * d ^ 2 / V) = d * Real.sqrt (U / V) := by
      rw [show U * d ^ 2 / V = d ^ 2 * (U / V) by ring]
      rw [Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd.le]
    rw [hsq_d, hu1, neg_neg]
    have hR_eq : -b + d * Real.sqrt (U / V) + l * Real.sqrt U = 0 := by
      simpa [R_p3, b, d, U, V] using hR
    linarith
  · have h21 : (shot_u l) 2 - (shot_u l) 1 = -(U * d ^ 2 / V) := by
      linarith [hdiff12]
    have h21_neg : (shot_u l) 2 - (shot_u l) 1 < 0 := by
      rw [h21]
      have : 0 < U * d ^ 2 / V := div_pos (mul_pos hU (sq_pos_of_pos hd)) hV
      linarith
    have hu2_neg : (shot_u l) 2 < 0 := by
      rw [hu2]
      have : 0 < U / V := div_pos hU hV
      linarith
    rw [phi32_neg h21_neg, phi32_neg hu2_neg, h21, neg_neg, hu2, neg_neg]
    have hsq_d : Real.sqrt (U * d ^ 2 / V) = d * Real.sqrt (U / V) := by
      rw [show U * d ^ 2 / V = d ^ 2 * (U / V) by ring]
      rw [Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd.le]
    rw [hsq_d]
    dsimp [d]; ring
  · refine ⟨by rw [hu0]; norm_num, by rw [hu1]; linarith, by rw [hu2]; exact neg_lt_zero.mpr (div_pos hU hV)⟩

theorem free_center_plane :
    ∀ x z : ℝ, (x, z) ≠ (0, 0) →
      (|0 - x| ^ (3 / 2 : ℝ) + |z - 0| ^ (3 / 2 : ℝ)) /
        (|x| ^ (3 / 2 : ℝ) + |0| ^ (3 / 2 : ℝ) + |z| ^ (3 / 2 : ℝ)) = 1 := by
  intro x z hxz
  have h0 : |(0 : ℝ)| ^ (3 / 2 : ℝ) = 0 := by simp
  have hden : 0 < |x| ^ (3 / 2 : ℝ) + |0| ^ (3 / 2 : ℝ) + |z| ^ (3 / 2 : ℝ) := by
    rw [h0]
    by_cases hx : x = 0
    · have hz : z ≠ 0 := fun h => hxz (Prod.ext hx h)
      have hz_pos : 0 < |z| ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (abs_pos.mpr hz) _
      have hx_nn : 0 ≤ |x| ^ (3 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg x) _
      linarith
    · have hx_pos : 0 < |x| ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (abs_pos.mpr hx) _
      have hz_nn : 0 ≤ |z| ^ (3 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg z) _
      linarith
  rw [div_eq_one_iff_eq (ne_of_gt hden)]
  simp [sub_zero, zero_sub, abs_neg]

private lemma rpow32_convex_comb {w a x y : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) (hwa : w + a = 1) :
    |w * x + a * y| ^ (3 / 2 : ℝ) ≤ w * |x| ^ (3 / 2 : ℝ) + a * |y| ^ (3 / 2 : ℝ) := by
  set s := Real.sqrt |x|
  set t := Real.sqrt |y|
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = |x| := Real.sq_sqrt (abs_nonneg x)
  have ht2 : t ^ 2 = |y| := Real.sq_sqrt (abs_nonneg y)
  have hx32 : |x| ^ (3 / 2 : ℝ) = s ^ 3 := by
    rw [abs_rpow_three_halves, ← hs2, Real.sqrt_sq hs]; ring
  have hy32 : |y| ^ (3 / 2 : ℝ) = t ^ 3 := by
    rw [abs_rpow_three_halves, ← ht2, Real.sqrt_sq ht]; ring
  have hcomb_nn : 0 ≤ w * |x| + a * |y| := add_nonneg (mul_nonneg hw (abs_nonneg x)) (mul_nonneg ha (abs_nonneg y))
  have htri : |w * x + a * y| ≤ w * |x| + a * |y| := by
    calc |w * x + a * y| ≤ |w * x| + |a * y| := abs_add_le _ _
    _ = w * |x| + a * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg ha]
  have hmono : |w * x + a * y| ^ (3 / 2 : ℝ) ≤ (w * |x| + a * |y|) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (abs_nonneg _) htri (by norm_num)
  have hpoly : (w * s ^ 3 + a * t ^ 3) ^ 2 - (w * s ^ 2 + a * t ^ 2) ^ 3 =
      w * a * (s - t) ^ 2 * (w * s ^ 2 * (s ^ 2 + 2 * s * t) + a * t ^ 2 * (t ^ 2 + 2 * s * t)) := by
    have hsum : w ^ 2 - w ^ 3 = w ^ 2 * a := by
      calc w ^ 2 - w ^ 3 = w ^ 2 * (1 - w) := by ring
      _ = w ^ 2 * a := by rw [← hwa]; ring
    have hsum2 : a ^ 2 - a ^ 3 = a ^ 2 * w := by
      calc a ^ 2 - a ^ 3 = a ^ 2 * (1 - a) := by ring
      _ = a ^ 2 * w := by rw [← hwa]; ring
    have h2wa : (2 : ℝ) * w * a = w * a * (2 * w + 2 * a) := by
      calc 2 * w * a = 2 * w * a * 1 := by ring
      _ = 2 * w * a * (w + a) := by rw [hwa]
      _ = w * a * (2 * w + 2 * a) := by ring
    linear_combination hsum * s ^ 6 + hsum2 * t ^ 6 + h2wa * s ^ 3 * t ^ 3
  have hsq_le : (w * |x| + a * |y|) ^ 3 ≤ (w * |x| ^ (3 / 2 : ℝ) + a * |y| ^ (3 / 2 : ℝ)) ^ 2 := by
    rw [hx32, hy32, ← hs2, ← ht2]
    have hterm : 0 ≤ w * a * (s - t) ^ 2 *
        (w * s ^ 2 * (s ^ 2 + 2 * s * t) + a * t ^ 2 * (t ^ 2 + 2 * s * t)) := by
      positivity
    linarith
  have hrhs_nn : 0 ≤ w * |x| ^ (3 / 2 : ℝ) + a * |y| ^ (3 / 2 : ℝ) := by
    refine add_nonneg (mul_nonneg hw (Real.rpow_nonneg (abs_nonneg x) _))
      (mul_nonneg ha (Real.rpow_nonneg (abs_nonneg y) _))
  have hpow2 : ((w * |x| + a * |y|) ^ (3 / 2 : ℝ)) ^ 2 ≤
      (w * |x| ^ (3 / 2 : ℝ) + a * |y| ^ (3 / 2 : ℝ)) ^ 2 := by
    calc ((w * |x| + a * |y|) ^ (3 / 2 : ℝ)) ^ 2
        = ((w * |x| + a * |y|) ^ (3 / 2 : ℝ)) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = (w * |x| + a * |y|) ^ ((3 / 2 : ℝ) * 2) := (Real.rpow_mul hcomb_nn _ _).symm
      _ = (w * |x| + a * |y|) ^ ((3 : ℕ) : ℝ) := by norm_num
      _ = (w * |x| + a * |y|) ^ 3 := Real.rpow_natCast _ 3
      _ ≤ (w * |x| ^ (3 / 2 : ℝ) + a * |y| ^ (3 / 2 : ℝ)) ^ 2 := hsq_le
  have hbound := le_of_sq_le_sq hpow2 hrhs_nn
  exact hmono.trans hbound

private lemma rpow32_mul_abs {c x : ℝ} : |c * x| ^ (3 / 2 : ℝ) = |c| ^ (3 / 2 : ℝ) * |x| ^ (3 / 2 : ℝ) := by
  rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg x)]

theorem nodal_plane_le (l : ℝ) (hl : l ∈ Set.Ioo (1 - 2 * e_val) (1 - e_val))
    (hR : R_p3 l = 0) :
    ∀ c1 c2 : ℝ,
      rayleigh_num ![c1, c2 * shot_u l 1, c2 * shot_u l 2] ≤
        l * rayleigh_den ![c1, c2 * shot_u l 1, c2 * shot_u l 2] := by
  intro c1 c2
  obtain ⟨hk0, hk1, hk2, hu0p, hu1n, hu2n⟩ := glue_three l hl hR
  set u := shot_u l
  set U := -u 1
  have hu0 : u 0 = 1 := by simp [u, shot_u]
  have hU_pos : 0 < U := by dsimp [U]; linarith
  have h1pU : 0 < 1 + U := by linarith
  have hk0_id : u 0 * phi32 (u 0 - u 1) + (-t_val - l) * (u 0 * phi32 (u 0)) = 0 := by
    calc u 0 * phi32 (u 0 - u 1) + (-t_val - l) * (u 0 * phi32 (u 0))
        = u 0 * (phi32 (u 0 - u 1) + (-t_val - l) * phi32 (u 0)) := by ring
      _ = 0 := by rw [hk0, mul_zero]
  have hk1_id : u 1 * phi32 (u 1 - u 0) + u 1 * phi32 (u 1 - u 2) + (0 - l) * (u 1 * phi32 (u 1)) = 0 := by
    calc u 1 * phi32 (u 1 - u 0) + u 1 * phi32 (u 1 - u 2) + (0 - l) * (u 1 * phi32 (u 1))
        = u 1 * (phi32 (u 1 - u 0) + phi32 (u 1 - u 2) + (0 - l) * phi32 (u 1)) := by ring
      _ = 0 := by rw [hk1, mul_zero]
  have hk2_id : u 2 * phi32 (u 2 - u 1) + (t_val - l) * (u 2 * phi32 (u 2)) = 0 := by
    calc u 2 * phi32 (u 2 - u 1) + (t_val - l) * (u 2 * phi32 (u 2))
        = u 2 * (phi32 (u 2 - u 1) + (t_val - l) * phi32 (u 2)) := by ring
      _ = 0 := by rw [hk2, mul_zero]
  have hphi_skew : phi32 (u 1 - u 2) = -phi32 (u 2 - u 1) := by
    rcases lt_trichotomy (u 1 - u 2) 0 with hlt | heq | hgt
    · have hgt' : 0 < u 2 - u 1 := by linarith
      rw [phi32_neg hlt, phi32_nonneg hgt'.le, show -(u 1 - u 2) = u 2 - u 1 by ring]
    · have heq' : u 2 - u 1 = 0 := by linarith
      rw [heq, heq', phi32_nonneg le_rfl, Real.sqrt_zero, neg_zero]
    · have hlt' : u 2 - u 1 < 0 := by linarith
      rw [phi32_nonneg hgt.le, phi32_neg hlt', show -(u 2 - u 1) = u 1 - u 2 by ring, neg_neg]
  have hdiff01_id : u 0 - u 1 = 1 + U := by rw [hu0]; change 1 - u 1 = 1 + (-u 1); ring
  have hk0_pow : (1 + U) ^ (1 / 2 : ℝ) - t_val = l := by
    have h1 := hk0_id
    have hphi1 : phi32 (1 : ℝ) = 1 := by rw [phi32_nonneg (by norm_num), Real.sqrt_one]
    have hphi_1pU : phi32 (1 + U) = (1 + U) ^ (1 / 2 : ℝ) := by
      rw [phi32_nonneg h1pU.le, Real.sqrt_eq_rpow]
    rw [hdiff01_id, hu0, one_mul, one_mul, hphi1, hphi_1pU] at h1
    linarith
  have hk_neg_piece :
      U * (1 + U) ^ (1 / 2 : ℝ) + |u 2 - u 1| ^ (3 / 2 : ℝ) + t_val * |u 2| ^ (3 / 2 : ℝ) =
        l * (|u 1| ^ (3 / 2 : ℝ) + |u 2| ^ (3 / 2 : ℝ)) := by
    have h12sum : u 1 * phi32 (u 1 - u 2) + u 2 * phi32 (u 2 - u 1) = |u 2 - u 1| ^ (3 / 2 : ℝ) := by
      rw [hphi_skew]
      calc u 1 * (-phi32 (u 2 - u 1)) + u 2 * phi32 (u 2 - u 1)
          = (u 2 - u 1) * phi32 (u 2 - u 1) := by ring
        _ = |u 2 - u 1| ^ (3 / 2 : ℝ) := mul_phi32
    have hu1_phi : u 1 * phi32 (u 1 - u 0) = U * (1 + U) ^ (1 / 2 : ℝ) := by
      have hneg : u 1 - u 0 < 0 := by rw [hu0]; linarith
      rw [phi32_neg hneg]
      have hneg_eq : -(u 1 - u 0) = 1 + U := by rw [hu0]; change -(u 1 - 1) = 1 + (-u 1); ring
      rw [hneg_eq, Real.sqrt_eq_rpow]
      have hu1_eq : u 1 = -U := (neg_neg (u 1)).symm
      rw [hu1_eq]; ring
    have hsum := congrArg₂ (· + ·) hk1_id hk2_id
    rw [mul_phi32, mul_phi32] at hsum
    linarith
  have hcross :
      |c2 * u 1 - c1| ^ (3 / 2 : ℝ) ≤
        (1 + U) ^ (1 / 2 : ℝ) * |c1| ^ (3 / 2 : ℝ) +
          U * (1 + U) ^ (1 / 2 : ℝ) * |c2| ^ (3 / 2 : ℝ) := by
    have hw : 0 ≤ 1 / (1 + U) := by positivity
    have ha : 0 ≤ U / (1 + U) := by positivity
    have hwa : 1 / (1 + U) + U / (1 + U) = 1 := by
      field_simp [h1pU.ne']
    have hlin : c2 * u 1 - c1 =
        (1 / (1 + U)) * (-(1 + U) * c1) + (U / (1 + U)) * (-(1 + U) * c2) := by
      have hu1_eq : u 1 = -U := by dsimp [U]; ring
      rw [hu1_eq]
      field_simp [h1pU.ne']
      ring
    have hconv := rpow32_convex_comb hw ha hwa (x := -(1 + U) * c1) (y := -(1 + U) * c2)
    rw [← hlin] at hconv
    have hx_eq : |-(1 + U) * c1| ^ (3 / 2 : ℝ) = (1 + U) ^ (3 / 2 : ℝ) * |c1| ^ (3 / 2 : ℝ) := by
      rw [abs_mul, abs_neg, abs_of_pos h1pU, Real.mul_rpow h1pU.le (abs_nonneg c1)]
    have hy_eq : |-(1 + U) * c2| ^ (3 / 2 : ℝ) = (1 + U) ^ (3 / 2 : ℝ) * |c2| ^ (3 / 2 : ℝ) := by
      rw [abs_mul, abs_neg, abs_of_pos h1pU, Real.mul_rpow h1pU.le (abs_nonneg c2)]
    have hpow_div : (1 + U) ^ (3 / 2 : ℝ) / (1 + U) = (1 + U) ^ (1 / 2 : ℝ) := by
      have h1 : (1 + U) ^ (3 / 2 : ℝ) = (1 + U) * (1 + U) ^ (1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h1pU, Real.rpow_one]
      rw [h1]
      field_simp [h1pU.ne']
    calc |c2 * u 1 - c1| ^ (3 / 2 : ℝ)
        ≤ (1 / (1 + U)) * ((1 + U) ^ (3 / 2 : ℝ) * |c1| ^ (3 / 2 : ℝ)) +
            (U / (1 + U)) * ((1 + U) ^ (3 / 2 : ℝ) * |c2| ^ (3 / 2 : ℝ)) := by
          rw [hx_eq, hy_eq] at hconv; exact hconv
      _ = (1 + U) ^ (1 / 2 : ℝ) * |c1| ^ (3 / 2 : ℝ) +
            U * (1 + U) ^ (1 / 2 : ℝ) * |c2| ^ (3 / 2 : ℝ) := by
          have ha1 : 1 / (1 + U) * ((1 + U) ^ (3 / 2 : ℝ) * |c1| ^ (3 / 2 : ℝ)) =
              ((1 + U) ^ (3 / 2 : ℝ) / (1 + U)) * |c1| ^ (3 / 2 : ℝ) := by ring
          have ha2 : U / (1 + U) * ((1 + U) ^ (3 / 2 : ℝ) * |c2| ^ (3 / 2 : ℝ)) =
              U * ((1 + U) ^ (3 / 2 : ℝ) / (1 + U)) * |c2| ^ (3 / 2 : ℝ) := by ring
          rw [ha1, ha2, hpow_div]
  have hnum_eval :
      rayleigh_num ![c1, c2 * u 1, c2 * u 2] =
        |c2 * u 1 - c1| ^ (3 / 2 : ℝ) + |c2| ^ (3 / 2 : ℝ) * |u 2 - u 1| ^ (3 / 2 : ℝ) -
          t_val * |c1| ^ (3 / 2 : ℝ) + t_val * (|c2| ^ (3 / 2 : ℝ) * |u 2| ^ (3 / 2 : ℝ)) := by
    unfold rayleigh_num
    change |c2 * u 1 - c1| ^ (3 / 2 : ℝ) + |c2 * u 2 - c2 * u 1| ^ (3 / 2 : ℝ) -
        t_val * |c1| ^ (3 / 2 : ℝ) + t_val * |c2 * u 2| ^ (3 / 2 : ℝ) = _
    have h21_eq : |c2 * u 2 - c2 * u 1| ^ (3 / 2 : ℝ) = |c2| ^ (3 / 2 : ℝ) * |u 2 - u 1| ^ (3 / 2 : ℝ) := by
      rw [show c2 * u 2 - c2 * u 1 = c2 * (u 2 - u 1) by ring, rpow32_mul_abs]
    rw [h21_eq, rpow32_mul_abs]
  have hden_eval :
      rayleigh_den ![c1, c2 * u 1, c2 * u 2] =
        |c1| ^ (3 / 2 : ℝ) + |c2| ^ (3 / 2 : ℝ) * (|u 1| ^ (3 / 2 : ℝ) + |u 2| ^ (3 / 2 : ℝ)) := by
    unfold rayleigh_den
    change |c1| ^ (3 / 2 : ℝ) + |c2 * u 1| ^ (3 / 2 : ℝ) + |c2 * u 2| ^ (3 / 2 : ℝ) = _
    rw [rpow32_mul_abs, rpow32_mul_abs]; ring
  change rayleigh_num ![c1, c2 * u 1, c2 * u 2] ≤ l * rayleigh_den ![c1, c2 * u 1, c2 * u 2]
  rw [hnum_eval, hden_eval]
  have hc1_nn : 0 ≤ |c1| ^ (3 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg c1) _
  have hc2_nn : 0 ≤ |c2| ^ (3 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg c2) _
  have hpiece1 : ((1 + U) ^ (1 / 2 : ℝ) - t_val) * |c1| ^ (3 / 2 : ℝ) = l * |c1| ^ (3 / 2 : ℝ) := by
    rw [hk0_pow]
  have hpiece2 :
      |c2| ^ (3 / 2 : ℝ) * (U * (1 + U) ^ (1 / 2 : ℝ) + |u 2 - u 1| ^ (3 / 2 : ℝ) + t_val * |u 2| ^ (3 / 2 : ℝ)) =
        l * (|c2| ^ (3 / 2 : ℝ) * (|u 1| ^ (3 / 2 : ℝ) + |u 2| ^ (3 / 2 : ℝ))) := by
    rw [hk_neg_piece]; ring
  linarith

private lemma abs_rpow32_lip_unit {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a ^ (3 / 2 : ℝ) - b ^ (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) * |a - b| := by
  by_cases h : a ≤ b
  · have h1 : a ^ (3 / 2 : ℝ) ≤ b ^ (3 / 2 : ℝ) := Real.rpow_le_rpow ha0 h (by norm_num)
    have h2 : 0 ≤ (3 / 2 : ℝ) * |a - b| := by positivity
    linarith
  · have hba : b < a := lt_of_not_ge h
    set x := Real.sqrt a
    set y := Real.sqrt b
    have hx0 : 0 ≤ x := Real.sqrt_nonneg a
    have hy0 : 0 ≤ y := Real.sqrt_nonneg b
    have hx1 : x ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
    have hy1 : y ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hb1
    have hyx : y ≤ x := Real.sqrt_le_sqrt hba.le
    have hx2 : x ^ 2 = a := Real.sq_sqrt ha0
    have hy2 : y ^ 2 = b := Real.sq_sqrt hb0
    have ha32 : a ^ (3 / 2 : ℝ) = x ^ 3 := by
      rw [rpow_three_halves_eq ha0, ← hx2, Real.sqrt_sq hx0]; ring
    have hb32 : b ^ (3 / 2 : ℝ) = y ^ 3 := by
      rw [rpow_three_halves_eq hb0, ← hy2, Real.sqrt_sq hy0]; ring
    have hxy_bound : x ^ 2 + x * y + y ^ 2 ≤ (3 / 2 : ℝ) * (x + y) := by
      nlinarith
    have hdiff : x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) := by ring
    have hsqdiff : a - b = (x - y) * (x + y) := by rw [← hx2, ← hy2]; ring
    have hab_abs : a - b ≤ |a - b| := le_abs_self _
    have hxy_nn : 0 ≤ x - y := sub_nonneg.mpr hyx
    have hmul : (x - y) * (x ^ 2 + x * y + y ^ 2) ≤ (x - y) * ((3 / 2 : ℝ) * (x + y)) :=
      mul_le_mul_of_nonneg_left hxy_bound hxy_nn
    rw [ha32, hb32]
    linarith

private lemma rpow32_scale {M x : ℝ} (hM : 0 < M) :
    |x| ^ (3 / 2 : ℝ) = M ^ (3 / 2 : ℝ) * |x / M| ^ (3 / 2 : ℝ) := by
  conv_lhs => rw [show x = M * (x / M) by field_simp [hM.ne']]
  rw [rpow32_mul_abs, abs_of_pos hM]

theorem tilt_floor (u : Fin 3 → ℝ) :
    -(t_val ^ 3) * rayleigh_den u ≤ rayleigh_num u := by
  by_cases hu : u = 0
  · subst hu; simp [rayleigh_num, rayleigh_den]
  · set M := max (max |u 0| |u 1|) |u 2|
    have hM_ge0 : |u 0| ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hM_ge1 : |u 1| ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have hM_ge2 : |u 2| ≤ M := le_max_right _ _
    have hM_pos : 0 < M := by
      by_contra hle
      have hM0 : M ≤ 0 := not_lt.mp hle
      have h0 : u 0 = 0 := abs_eq_zero.mp (le_antisymm (hM_ge0.trans hM0) (abs_nonneg _))
      have h1 : u 1 = 0 := abs_eq_zero.mp (le_antisymm (hM_ge1.trans hM0) (abs_nonneg _))
      have h2 : u 2 = 0 := abs_eq_zero.mp (le_antisymm (hM_ge2.trans hM0) (abs_nonneg _))
      exact hu (funext fun i => by fin_cases i <;> assumption)
    set v : Fin 3 → ℝ := fun i => u i / M
    have hv0 : |v 0| ≤ 1 := by
      dsimp [v]; rw [abs_div, abs_of_pos hM_pos, div_le_one hM_pos]; exact hM_ge0
    have hv1 : |v 1| ≤ 1 := by
      dsimp [v]; rw [abs_div, abs_of_pos hM_pos, div_le_one hM_pos]; exact hM_ge1
    have hv2 : |v 2| ≤ 1 := by
      dsimp [v]; rw [abs_div, abs_of_pos hM_pos, div_le_one hM_pos]; exact hM_ge2
    have hden_ge1 : 1 ≤ rayleigh_den v := by
      dsimp [rayleigh_den]
      have ha : 0 ≤ |v 0| ^ (3 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
      have hb : 0 ≤ |v 1| ^ (3 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
      have hc : 0 ≤ |v 2| ^ (3 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
      rcases max_cases (max |u 0| |u 1|) |u 2| with ⟨hM_eq, _⟩ | ⟨hM_eq, _⟩
      · rcases max_cases |u 0| |u 1| with ⟨h01_eq, _⟩ | ⟨h01_eq, _⟩
        · have hv0_eq : |v 0| = 1 := by
            dsimp [v]; rw [abs_div, abs_of_pos hM_pos, div_eq_one_iff_eq hM_pos.ne']
            exact h01_eq.symm.trans hM_eq.symm
          rw [hv0_eq, Real.one_rpow]; linarith
        · have hv1_eq : |v 1| = 1 := by
            dsimp [v]; rw [abs_div, abs_of_pos hM_pos, div_eq_one_iff_eq hM_pos.ne']
            exact h01_eq.symm.trans hM_eq.symm
          rw [hv1_eq, Real.one_rpow]; linarith
      · have hv2_eq : |v 2| = 1 := by
          dsimp [v]; rw [abs_div, abs_of_pos hM_pos, div_eq_one_iff_eq hM_pos.ne']
          exact hM_eq.symm
        rw [hv2_eq, Real.one_rpow]; linarith
    have hlip := abs_rpow32_lip_unit (abs_nonneg (v 0)) hv0 (abs_nonneg (v 2)) hv2
    have htri : |(|v 0| - |v 2|)| ≤ |v 1 - v 0| + |v 2 - v 1| := by
      calc |(|v 0| - |v 2|)| ≤ |v 0 - v 2| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |(v 0 - v 1) + (v 1 - v 2)| := by ring_nf
      _ ≤ |v 0 - v 1| + |v 1 - v 2| := abs_add_le _ _
      _ = |v 1 - v 0| + |v 2 - v 1| := by rw [abs_sub_comm (v 0) (v 1), abs_sub_comm (v 1) (v 2)]
    set z1 := Real.sqrt |v 1 - v 0|
    set z2 := Real.sqrt |v 2 - v 1|
    have hz1_nn : 0 ≤ z1 := Real.sqrt_nonneg _
    have hz2_nn : 0 ≤ z2 := Real.sqrt_nonneg _
    have hz1_sq : z1 ^ 2 = |v 1 - v 0| := Real.sq_sqrt (abs_nonneg _)
    have hz2_sq : z2 ^ 2 = |v 2 - v 1| := Real.sq_sqrt (abs_nonneg _)
    have hz1_3 : |v 1 - v 0| ^ (3 / 2 : ℝ) = z1 ^ 3 := by
      rw [abs_rpow_three_halves, ← hz1_sq, Real.sqrt_sq hz1_nn]; ring
    have hz2_3 : |v 2 - v 1| ^ (3 / 2 : ℝ) = z2 ^ 3 := by
      rw [abs_rpow_three_halves, ← hz2_sq, Real.sqrt_sq hz2_nn]; ring
    have ht_nn : 0 ≤ t_val := by unfold t_val; norm_num
    have hpoly1 : 0 ≤ z1 ^ 3 - (3 / 2 : ℝ) * t_val * z1 ^ 2 + (1 / 2 : ℝ) * t_val ^ 3 := by
      have hid : z1 ^ 3 - (3 / 2 : ℝ) * t_val * z1 ^ 2 + (1 / 2 : ℝ) * t_val ^ 3 =
          (z1 - t_val) ^ 2 * (z1 + t_val / 2) := by ring
      rw [hid]; positivity
    have hpoly2 : 0 ≤ z2 ^ 3 - (3 / 2 : ℝ) * t_val * z2 ^ 2 + (1 / 2 : ℝ) * t_val ^ 3 := by
      have hid : z2 ^ 3 - (3 / 2 : ℝ) * t_val * z2 ^ 2 + (1 / 2 : ℝ) * t_val ^ 3 =
          (z2 - t_val) ^ 2 * (z2 + t_val / 2) := by ring
      rw [hid]; positivity
    have hv_floor : -(t_val ^ 3) * rayleigh_den v ≤ rayleigh_num v := by
      dsimp [rayleigh_num]
      have ht_lip : t_val * (|v 0| ^ (3 / 2 : ℝ) - |v 2| ^ (3 / 2 : ℝ)) ≤
          (3 / 2 : ℝ) * t_val * (z1 ^ 2 + z2 ^ 2) := by
        calc t_val * (|v 0| ^ (3 / 2 : ℝ) - |v 2| ^ (3 / 2 : ℝ))
            ≤ t_val * ((3 / 2 : ℝ) * |(|v 0| - |v 2|)|) := mul_le_mul_of_nonneg_left hlip ht_nn
          _ ≤ t_val * ((3 / 2 : ℝ) * (|v 1 - v 0| + |v 2 - v 1|)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri (by norm_num)) ht_nn
          _ = (3 / 2 : ℝ) * t_val * (z1 ^ 2 + z2 ^ 2) := by rw [hz1_sq, hz2_sq]; ring
      have ht3_nn : 0 ≤ t_val ^ 3 := pow_nonneg ht_nn 3
      have hden_mul : -(t_val ^ 3) * rayleigh_den v ≤ -(t_val ^ 3) := by
        nlinarith
      linarith
    have hM32_pos : 0 ≤ M ^ (3 / 2 : ℝ) := Real.rpow_nonneg hM_pos.le _
    have hnum_scale : rayleigh_num u = M ^ (3 / 2 : ℝ) * rayleigh_num v := by
      dsimp [rayleigh_num, v]
      have h01 : |u 1 - u 0| ^ (3 / 2 : ℝ) = M ^ (3 / 2 : ℝ) * |u 1 / M - u 0 / M| ^ (3 / 2 : ℝ) := by
        rw [show u 1 / M - u 0 / M = (u 1 - u 0) / M by ring]
        exact rpow32_scale hM_pos
      have h12 : |u 2 - u 1| ^ (3 / 2 : ℝ) = M ^ (3 / 2 : ℝ) * |u 2 / M - u 1 / M| ^ (3 / 2 : ℝ) := by
        rw [show u 2 / M - u 1 / M = (u 2 - u 1) / M by ring]
        exact rpow32_scale hM_pos
      have h0 : |u 0| ^ (3 / 2 : ℝ) = M ^ (3 / 2 : ℝ) * |u 0 / M| ^ (3 / 2 : ℝ) := rpow32_scale hM_pos
      have h2 : |u 2| ^ (3 / 2 : ℝ) = M ^ (3 / 2 : ℝ) * |u 2 / M| ^ (3 / 2 : ℝ) := rpow32_scale hM_pos
      rw [h01, h12, h0, h2]; ring
    have hden_scale : rayleigh_den u = M ^ (3 / 2 : ℝ) * rayleigh_den v := by
      dsimp [rayleigh_den, v]
      have h0 : |u 0| ^ (3 / 2 : ℝ) = M ^ (3 / 2 : ℝ) * |u 0 / M| ^ (3 / 2 : ℝ) := rpow32_scale hM_pos
      have h1 : |u 1| ^ (3 / 2 : ℝ) = M ^ (3 / 2 : ℝ) * |u 1 / M| ^ (3 / 2 : ℝ) := rpow32_scale hM_pos
      have h2 : |u 2| ^ (3 / 2 : ℝ) = M ^ (3 / 2 : ℝ) * |u 2 / M| ^ (3 / 2 : ℝ) := rpow32_scale hM_pos
      rw [h0, h1, h2]; ring
    rw [hnum_scale, hden_scale]
    calc -(t_val ^ 3) * (M ^ (3 / 2 : ℝ) * rayleigh_den v)
        = M ^ (3 / 2 : ℝ) * (-(t_val ^ 3) * rayleigh_den v) := by ring
      _ ≤ M ^ (3 / 2 : ℝ) * rayleigh_num v := mul_le_mul_of_nonneg_left hv_floor hM32_pos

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
  obtain ⟨l2, hl2_mem, hl2_R⟩ := shot_exists
  refine ⟨-(t_val ^ 3), l2, le_rfl, hl2_mem.2.le, tilt_floor, ⟨l2, hl2_mem, hl2_R, rfl, nodal_plane_le l2 hl2_mem hl2_R⟩, ?_⟩
  have hl2_ub : l2 < 1 - e_val := hl2_mem.2
  unfold t_val e_val at *
  linarith

end DiscreteOddPathGap
