module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Basic
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Norm
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The response of the affine inner law can be read from the two
magnetic means. Only the ratio of its coefficients to the trial
coefficient enters the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory
open StatisticalMechanics.FixedCenter.Large.Cylinder (sq_integral_mul_le)

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [OpensMeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]
  {v r : Z → ℝ} {m g : Z → Fin 2 → ℝ} {b : Fin 2 → ℝ} {c B e : ℝ}

private theorem finite {f : Z → ℝ} (hf : Continuous f) : Integrable f ρ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem scalar {d t u : ℝ} (hc : 0 < c) (hb : |d| ≤ B) (he : |u - c * t| ≤ e) :
    |d * t - d / c * u| ≤ B / c * e := by
  rw [show d * t - d / c * u = d / c * (c * t - u) by field_simp,
    abs_mul, abs_div, abs_of_pos hc, abs_sub_comm]
  exact mul_le_mul (div_le_div_of_nonneg_right hb hc.le) he (abs_nonneg _)
    (div_nonneg ((abs_nonneg _).trans hb) hc.le)

private theorem pair (d x : Fin 2 → ℝ) {a : ℝ} (hd : ∀ i, |d i| ≤ a) :
    (∑ i, d i * x i) ^ 2 ≤ 2 * a ^ 2 * ∑ i, x i ^ 2 := by
  have h (i : Fin 2) : (d i * x i) ^ 2 ≤ a ^ 2 * x i ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hd _).trans (le_abs_self _))) (sq_nonneg _)
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  linarith only [h 0, h 1, sq_nonneg (d 0 * x 0 - d 1 * x 1)]

/-- The same scalar coefficient is used in both trial coordinates, as
required by the two planar symmetries. The direction has mean zero, so
the constant term in the affine approximation makes no contribution. -/
theorem signal (hv : Continuous v) (hz : (∫ z, v z ∂ρ) = 0) (hr : Continuous r)
    (hm : ∀ i, Continuous fun z => m z i)
    (hc : 0 < c) (hb : ∀ i, |b i| ≤ B)
    (ha : ∀ᵐ z ∂ρ, r z = 1 + ∑ i, b i * g z i)
    (he : ∀ᵐ z ∂ρ, ∀ i, |m z i - c * g z i| ≤ e) :
    (∫ z, v z * r z ∂ρ) ^ 2 ≤
      4 * (B / c) ^ 2 * (∑ i, (∫ z, v z * m z i ∂ρ) ^ 2) +
      8 * (B / c) ^ 2 * e ^ 2 * ∫ z, v z ^ 2 ∂ρ := by
  let d := fun i => b i / c
  let f := fun z => r z - 1 - ∑ i, d i * m z i
  have hf : Continuous f := by
    simp only [f, Fin.sum_univ_two]
    exact (hr.sub continuous_const).sub
      ((continuous_const.mul (hm 0)).add (continuous_const.mul (hm 1)))
  have hu : (∫ z, f z ^ 2 ∂ρ) ≤ (2 * (B / c * e)) ^ 2 := by
    apply le_trans _ (show (∫ _ : Z, (2 * (B / c * e)) ^ 2 ∂ρ) ≤ _ from by simp)
    apply integral_mono_ae (finite (by fun_prop)) (integrable_const _)
    filter_upwards [ha, he] with z h₁ h₂
    apply sq_le_sq.mpr
    apply le_trans _ (le_abs_self _)
    have eq : f z = ∑ i, (b i * g z i - d i * m z i) := by
      unfold f
      rw [h₁, add_sub_cancel_left, Finset.sum_sub_distrib]
    rw [eq, Fin.sum_univ_two, two_mul]
    exact (abs_add_le _ _).trans (add_le_add (scalar hc (hb 0) (h₂ 0))
      (scalar hc (hb 1) (h₂ 1)))
  have hs := (sq_integral_mul_le hv hf).trans
    (mul_le_mul_of_nonneg_left hu (integral_nonneg fun _ => sq_nonneg _))
  have hd (i : Fin 2) : |d i| ≤ B / c := by
    rw [show d i = b i / c from rfl, abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right (hb i) hc.le
  let M := fun i => ∫ z, v z * m z i ∂ρ
  have eq : (∫ z, v z * f z ∂ρ) =
      (∫ z, v z * r z ∂ρ) - ∑ i, d i * M i := by
    have eq' (z : Z) : v z * f z =
        (v z * r z - v z) - ∑ i, d i * (v z * m z i) := by
      simp only [f, mul_sub, mul_one, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp_rw [eq']
    have hi (i) : Integrable (fun z => d i * (v z * m z i)) ρ :=
      (finite (hv.mul (hm i))).const_mul _
    have hj : Integrable (fun z => v z * r z) ρ := finite (hv.mul hr)
    rw [integral_sub (finite (by fun_prop)) (integrable_finsetSum _ fun i _ => hi i),
      integral_sub hj (finite hv), hz, sub_zero, integral_finsetSum _ fun i _ => hi i]
    simp only [integral_const_mul, M]
  rw [eq] at hs
  change _ ≤ 4 * (B / c) ^ 2 * (∑ i, M i ^ 2) + _
  linarith only [hs, pair d M hd, sq_nonneg ((∫ z, v z * r z ∂ρ) - 2 * ∑ i, d i * M i)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
