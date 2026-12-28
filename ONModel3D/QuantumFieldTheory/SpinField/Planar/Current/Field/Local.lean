module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Test

/-! It suffices to estimate the fourth power of the homogeneous response
on periodic cubes. The charge and split-pair tests refer to the selected
state itself. The volume threshold may depend on the field and radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open Filter NonGaussian Threshold Qualification
open IntegerCharge.Growth.History (State)
open StatisticalMechanics.PhaseDiagram.Threshold (Side)

variable {ν : State} {δ A a B C h : ℝ}

theorem slope_of_fourth (hh : 0 < h) {s : ℕ} (hs : 1 ≤ s) (hC : 0 < C)
    (hu : (h * ∑' x, response h x) ^ 4 ≤ C * Real.sqrt (work s h) * harmonic h ^ 4) :
    Slope s h (C ^ (1 / 4 : ℝ)) := by
  rw [slope_iff hh]
  have hp := harmonic_pos hh
  have hw := work_pos hs hh
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
  refine hu.trans_eq ?_
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hC.le,
    ← Real.rpow_mul_natCast hw.le,Real.sqrt_eq_rpow]
  norm_num

theorem slope_of_periodic (hh : 0 < h) {s : ℕ} (hs : 1 ≤ s) (hC : 0 < C)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ L : Side in atTop,
      (h * ∑ z, periodicResponse L h z) ^ 4 ≤
        C * Real.sqrt (work s h) * harmonic h ^ 4 + ε) :
    Slope s h (C ^ (1 / 4 : ℝ)) := by
  refine slope_of_fourth hh hs hC (le_of_forall_pos_le_add fun ε hε => ?_)
  exact le_of_tendsto (((response_sum hh).2.const_mul h).pow 4) (hu ε hε)

/-- Field test with two static, separated-point inputs and a local
fourth-power estimate. The latter only concerns fields with small work. -/
theorem test_of_local (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j))
    (ha : 0 < a) (hB : 0 < B)
    (hk : ∀ j : ℕ, ∀ h : ℝ, 0 < h → magnet h = a * Real.sqrt (boxDensity ν (2^j)) →
      Charge.axial (state h) (2^j) ≤ B * Charge.axial ν (2^j))
    (hsplit : ∀ L : ℕ, 1 ≤ L → ∃ D : ℝ, 0 < D ∧ ∀ j : ℕ, ∀ h : ℝ, 0 < h →
      magnet h = a * Real.sqrt (boxDensity ν (2^j)) →
      same h (Pi.single 0 ((L*2^j : ℕ) : ℤ)) * amplitude ν (2^j) ≤
        D * harmonic h * boxDensity ν (2^j))
    (hcost : ∀ b : ℝ, 0 < b → ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ h : ℝ, 0 < h →
      b * Real.sqrt (boxDensity ν (2^j)) ≤ magnet h →
      magnet h ≤ a * Real.sqrt (boxDensity ν (2^j)) →
      work (2^j) h ≤ 1 → ∀ ε : ℝ, 0 < ε → ∀ᶠ L : Side in atTop,
      (h * ∑ z, periodicResponse L h z) ^ 4 ≤
        C * Real.sqrt (work (2^j) h) * harmonic h ^ 4 + ε) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ s : ℕ, 1 ≤ s →
      magnet (dose ν s) ≤ D * Real.sqrt (boxDensity ν s) := by
  obtain ⟨c,hc,hl⟩ := lower_calibration hν ha hsplit
  obtain ⟨D,hD,hu⟩ := upper_calibration hν hδ hA hy ha hB hk
  refine test_of_history hν hδ hA hy ha hc hD
    (fun j v hv hm => ⟨hl j v hv hm,hu j v hv hm⟩) fun b hb => ?_
  obtain ⟨C,hC,ht⟩ := hcost b hb
  exact ⟨C ^ (1 / 4 : ℝ),by positivity,fun j v hv h₁ h₂ hw =>
    slope_of_periodic hv (show 0 < (2 : ℕ)^j by positivity) hC (ht j v hv h₁ h₂ hw)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
