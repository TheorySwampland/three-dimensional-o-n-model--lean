module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Total.Average

/-! Polynomial cost of the two simultaneous comparison estimates.
The fourth-root term spends two additional inverse powers of mesh
spacing since the depth is at most the inverse spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Price

variable {a B d C h P M β F : ℝ}

theorem total_zero (k : ℕ) (u : Test) (a B d C h : ℝ) :
    total k u a B d C h 0 1 =
      (144 * rigidCost u (span d) C * Probe.motionWeight a B * count k d ^ 4) *
        h⁻¹ ^ 12 := by
  simp [total,shiftPrice,axisPrice,channelPrice]
  ring

theorem total_zero_pos (k : ℕ) (u : Test) (ha : 0 < a) (hB : 1 ≤ B)
    (hd : 0 < d) (hC : 0 < C) (hh : 0 < h) :
    0 < total k u a B d C h 0 1 := by
  have hv := Probe.motionWeight_pos ha hB
  have hr := rigidCost_pos u (span_one hd) hC
  have ht := count_pos k hd
  rw [total_zero]
  positivity

theorem total_zero_le (k : ℕ) (u : Test) (ha : 0 < a) (hB : 1 ≤ B)
    (hd : 0 < d) (hC : 0 < C) (hh : 0 < h) (hs : h ≤ 1) :
    total k u a B d C h 0 1 ≤ total k u a B d C 1 0 1 * h⁻¹ ^ 35 := by
  have hv := Probe.motionWeight_pos ha hB
  have hr := rigidCost_pos u (span_one hd) hC
  have ht := count_pos k hd
  rw [total_zero,total_zero,inv_one,one_pow,mul_one]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ((one_le_inv₀ hh).mpr hs) (by norm_num)) (by positivity)

theorem shift_le (k : ℕ) (ha : 0 < a) (hB : 1 ≤ B)
    (hd : 0 < d) (hh : 0 < h) (hs : h ≤ 1) :
    shiftPrice h a B (count k d * h⁻¹ ^ 3) (span d) 1 ≤
      shiftPrice 1 a B (count k d) (span d) 1 * h⁻¹ ^ 24 := by
  have hc := axisPrice_pos k ha hB hd hh
  have ht := (one_le_inv₀ hh).mpr hs
  have hu : count k d * h⁻¹ ^ 3 + 1 ≤ (count k d + 1) * h⁻¹ ^ 3 := by
    rw [add_mul,one_mul]
    exact add_le_add le_rfl (one_le_pow₀ ht)
  refine (mul_le_mul_of_nonneg_right hu hc.le).trans_eq ?_
  simp only [shiftPrice,axisPrice,channelPrice,inv_one]
  ring

theorem total_one_le (k : ℕ) (u : Test) (ha : 0 < a) (hB : 1 ≤ B)
    (hd : 0 < d) (hC : 0 < C) (hh : 0 < h) (hs : h ≤ 1) :
    total k u a B d C h 1 0 ≤ total k u a B d C 1 1 0 * h⁻¹ ^ 33 := by
  have ht := (one_le_inv₀ hh).mpr hs
  have hr := rigidCost_pos u (span_one hd) hC
  have ht' := count_pos k hd
  have hv := axisPrice_pos k ha hB hd (h := 1) zero_lt_one
  rw [inv_one,one_pow,mul_one] at hv
  let R := 144 * count k d ^ 2 * rigidCost u (span d) C
  let Y := shiftPrice 1 a B (count k d) (span d) 1
  have hp : 0 ≤ R * Y := by
    unfold R Y shiftPrice
    positivity
  have hm := mul_le_mul_of_nonneg_left (shift_le k ha hB hd hh hs)
    (show 0 ≤ 144 * (count k d * h⁻¹ ^ 3) ^ 2 * rigidCost u (span d) C by positivity)
  have hq := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ht (show 30 ≤ (33 : ℕ) by norm_num)) hp
  simp only [total,inv_one,one_pow,mul_one,Real.sqrt_one,mul_zero,add_zero]
  rw [add_mul]
  refine add_le_add le_rfl (hm.trans ?_)
  change _ ≤ R * Y * h⁻¹ ^ 33
  refine le_trans ?_ hq
  unfold R Y
  exact le_of_eq (by ring)

def totalCost (k : ℕ) (u : Test) (a B d C P : ℝ) : ℝ :=
  total k u a B d C 1 1 0 * Real.sqrt (Real.sqrt (6 * count k d * P)) +
    total k u a B d C 1 0 1

theorem totalCost_pos (k : ℕ) (u : Test) (ha : 0 < a) (hB : 1 ≤ B)
    (hd : 0 < d) (hC : 0 < C) (hP : 0 < P) :
    0 < totalCost k u a B d C P := by
  have ht := count_pos k hd
  have hr := total_zero_pos k u ha hB hd hC (h := 1) zero_lt_one
  have hv := total_one_pos k u ha hB hd hC (h := 1) zero_lt_one
  unfold totalCost
  positivity

private theorem root_bound (k : ℕ) (hd : 0 < d) (hP : 0 < P) (hh : 0 < h)
    (hs : h ≤ 1) (hM : 1 ≤ M) (hm : h*M ≤ 1) (β : ℝ) :
    Real.sqrt (Real.sqrt (6 * (count k d * h⁻¹ ^ 3) *
      (P * M ^ (3:ℝ) * Real.exp (-(β*M))))) ≤
      Real.sqrt (Real.sqrt (6 * count k d * P)) * h⁻¹ ^ 2 *
        Real.sqrt (Real.sqrt (Real.exp (-(β*M)))) := by
  have ht := count_pos k hd
  have ht' := (one_le_inv₀ hh).mpr hs
  have hM' : M ≤ h⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hh).mpr ((mul_comm M h).trans_le hm)
  have ha : M ^ (3:ℝ) ≤ h⁻¹ ^ 3 := by
    rw [show M ^ (3:ℝ) = M ^ (3:ℕ) by norm_cast]
    exact pow_le_pow_left₀ (zero_le_one.trans hM) hM' _
  have hb := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hP.le)
      (Real.exp_pos (-(β*M))).le) (show 0 ≤ 6 * (count k d * h⁻¹ ^ 3) by positivity)
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ht' (show 6 ≤ (8:ℕ) by norm_num))
    (show 0 ≤ 6 * count k d * P by positivity)) (Real.exp_pos (-(β*M))).le
  have hq (x y : ℝ) (hx : 0 ≤ x) :
      Real.sqrt (Real.sqrt (x*y)) = Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt y) := by
    rw [Real.sqrt_mul hx,Real.sqrt_mul (Real.sqrt_nonneg _)]
  refine (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (hb.trans (le_trans ?_ hc)))).trans_eq ?_
  · exact le_of_eq (by ring)
  rw [hq _ _ (by positivity),hq _ _ (by positivity),
    show h⁻¹ ^ 8 = ((h⁻¹ ^ 2) ^ 2) ^ 2 by ring,Real.sqrt_sq (sq_nonneg _),
    Real.sqrt_sq (sq_nonneg _)]

theorem total_le (k : ℕ) (u : Test) (ha : 0 < a) (hB : 1 ≤ B)
    (hd : 0 < d) (hC : 0 < C) (hP : 0 < P) (hh : 0 < h) (hs : h ≤ 1)
    (hM : 1 ≤ M) (hm : h*M ≤ 1) (hF : 0 ≤ F) :
    total k u a B d C h (6 * (count k d * h⁻¹ ^ 3) *
      (P * M ^ (3:ℝ) * Real.exp (-(β*M)))) F ≤
      totalCost k u a B d C P * h⁻¹ ^ 35 *
        (Real.sqrt (Real.sqrt (Real.exp (-(β*M)))) + F) := by
  have hc := total_one_pos k u ha hB hd hC (h := 1) zero_lt_one
  have ht := total_zero_pos k u ha hB hd hC (h := 1) zero_lt_one
  have hp := pow_nonneg (inv_nonneg.mpr hh.le) 35
  rw [total_split,mul_add]
  unfold totalCost
  apply add_le_add
  · refine (mul_le_mul (total_one_le k u ha hB hd hC hh hs)
      (root_bound k hd hP hh hs hM hm β) (Real.sqrt_nonneg _) (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right ht.le) hp) (Real.sqrt_nonneg _))
    exact le_of_eq (by ring)
  exact mul_le_mul_of_nonneg_right ((total_zero_le k u ha hB hd hC hh hs).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (mul_nonneg hc.le (Real.sqrt_nonneg _))) hp)) hF

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Price
end
