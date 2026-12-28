module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Pole.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform remainder after removing the constant mode and the
first complex harmonic. Only the coefficients from the second one
onwards are assumed small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle

open Thermal.Length.Wire.Pole

theorem series {P : Circle → ℝ} {M B : ℝ} (hP : Continuous P) (h0 : mode P 0 = (M : ℂ))
    (h : ∀ n : ℕ, ‖mode P (n + 2)‖ ≤ B * (1 / 8 : ℝ) ^ n) (u : Circle) :
    |P u - M - 2 * (mode P 1 * (u : ℂ)).re| ≤ 4 * B := by
  obtain ⟨x,rfl⟩ := phase_surjective u
  have hG := (hasSum_geometric_of_lt_one (show 0 ≤ (1 / 8 : ℝ) by norm_num)
    (by norm_num)).mul_left B
  have hm : Summable (fun n : ℕ => ‖mode P n‖) :=
    (summable_nat_add_iff 2).mp (Summable.of_nonneg_of_le
      (fun _ => norm_nonneg _) h hG.summable)
  have hS : Summable (fourierCoeff (liftAngle hP)) := by
    apply Summable.of_nat_of_neg_add_one
    · exact Summable.of_norm_bounded hm fun n => (liftMode hP n).symm ▸ le_rfl
    · refine Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr hm) fun n => ?_
      rw [← Nat.cast_succ, liftMode_neg, Complex.norm_conj]
  have hv (k : ℤ) : ‖fourier k x‖ = 1 := Circle.norm_coe _
  have hF := (hasSum_nat_add_iff' 2).mpr
    (has_pointwise_sum_fourier_series_of_summable hS x).nat_add_neg
  have ht := hF.norm_le_of_bounded (hG.add hG) fun n => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hv, hv, mul_one, mul_one, liftMode, liftMode_neg, Complex.norm_conj]
    exact add_le_add (h n) (h n)
  have he : fourierCoeff (liftAngle hP) 0 = (M : ℂ) := (liftMode hP 0).trans h0
  have ht' := (Complex.abs_re_le_norm _).trans ht
  have h₁ : fourierCoeff (liftAngle hP) 1 = mode P 1 := liftMode hP 1
  have h₂ : fourierCoeff (liftAngle hP) (-1) = starRingEnd ℂ (mode P 1) := liftMode_neg hP 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, neg_zero,
    Nat.cast_one] at ht'
  simp only [he, h₁, h₂, fourier_zero, smul_eq_mul, mul_one, fourier_neg, fourier_one,
    ← map_mul, Complex.sub_re, Complex.add_re, Complex.conj_re, Complex.ofReal_re] at ht'
  simp only [liftAngle, ContinuousMap.coe_mk, Complex.ofReal_re] at ht'
  have hb := (norm_nonneg _).trans (h 0)
  rw [pow_zero, mul_one] at hb
  apply abs_le.mpr
  constructor <;> linarith only [hb, (abs_le.mp ht').1, (abs_le.mp ht').2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle
end
