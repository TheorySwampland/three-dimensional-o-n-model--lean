module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Axis.Direction

/-! The dyadic amplitude has half the logarithm of the axial
correlation. Rounding the radius and changing direction cost a
bounded additive error, uniform over all lattice displacements. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Axis

open NonGaussian Scaling.Collision Filter
open Growth.History (charge)

variable {ν : State} {D : ℝ}

theorem log_error (hν : IsFreeBoundaryState betaChi ν) (hD : 0 < D)
    (hc : Log.Approx (charge ν) (-D)) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, ∀ y : Site, 1 ≤ ‖y‖ →
      |Real.logb 2 (secondCorrelation ν y) + 2 * D * Real.logb 2 ‖y‖| ≤
        B + ε * Real.logb 2 ‖y‖ := by
  obtain ⟨C,_,h⟩ := hc _ (half_pos he)
  refine ⟨2 * |charge ν 0| + 2*C + 6*D + 3*ε, fun y hy => ?_⟩
  obtain ⟨n,hn,hn',hl,hu⟩ := bracket hν hy
  have h₁ := (abs_le.mp (h 0 (n+3) (Nat.zero_le _))).1
  have h₂ := (abs_le.mp (h 0 n (Nat.zero_le _))).2
  rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero, sub_zero] at h₁
  rw [Nat.cast_zero, sub_zero] at h₂
  have hε := mul_le_mul_of_nonneg_left hn he.le
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [h₁, hl, hε, mul_le_mul_of_nonneg_left hn hD.le, neg_le_abs (charge ν 0)]
  · linarith only [h₂, hu, hε, mul_le_mul_of_nonneg_left hn' hD.le,
      le_abs_self (charge ν 0), hD, he]

theorem exponent (hν : IsFreeBoundaryState betaChi ν) (hD : 0 < D)
    (hc : Log.Approx (charge ν) (-D)) : TwoPointExponent ν D := by
  intro ε he
  obtain ⟨B,hB⟩ := log_error hν hD hc (half_pos he)
  have ht := (Real.tendsto_logb_atTop one_lt_two).eventually (eventually_ge_atTop (B / (ε/2)))
  obtain ⟨L,hL⟩ := eventually_atTop.mp ((eventually_gt_atTop 1).and ht)
  refine ⟨L, (hL L le_rfl).1, fun y hy => ?_⟩
  obtain ⟨h₁,h₂⟩ := hL _ hy
  have hb := (div_le_iff₀ (half_pos he)).mp h₂
  have hp := zero_lt_one.trans h₁
  have hg : 0 < secondCorrelation ν y := by
    rw [secondCorrelation_eq]
    exact Qualification.kernel_pos hν _
  rw [← Real.logb_le_logb one_lt_two (Real.rpow_pos_of_pos hp _) hg,
    ← Real.logb_le_logb one_lt_two hg (Real.rpow_pos_of_pos hp _),
    Real.logb_rpow_eq_mul_logb_of_pos hp, Real.logb_rpow_eq_mul_logb_of_pos hp]
  obtain ⟨hl,hu⟩ := abs_le.mp (hB y h₁.le)
  exact ⟨by linarith only [hl,hb], by linarith only [hu,hb]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Axis
