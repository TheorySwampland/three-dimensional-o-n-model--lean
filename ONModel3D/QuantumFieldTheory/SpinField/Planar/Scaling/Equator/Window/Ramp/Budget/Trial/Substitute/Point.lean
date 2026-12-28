module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Basic
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Norm
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! At a fixed output, a small mixed density is paid for by the root
discrepancy itself. Elsewhere the difference of the two densities factors
as the sum and the difference of their square roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory
open StatisticalMechanics.FixedCenter.Large.Cylinder (sq_integral_mul_le)
open Relay (loss loss_nonneg)
open scoped Real

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [OpensMeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]
  {v k r : Z → ℝ}

/-- The squared root error, weighted by a perturbation of the prior. -/
def weighted (ρ : Measure Z) (v k r : Z → ℝ) :=
  ∫ z, v z ^ 2 * (√(k z) - √(r z)) ^ 2 ∂ρ

private theorem finite {f : Z → ℝ} (hf : Continuous f) : Integrable f ρ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem root_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ 2 * (√a - √b) ^ 2 + 2 * b := by
  nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, sq_nonneg (√a - 2 * √b)]

/-- A low average density forces a definite mean square-root discrepancy
at this output, regardless of the prior. -/
private theorem low (hk : Continuous k) (hr : Continuous r) (hpos : ∀ z, 0 ≤ k z)
    (hlo : ∀ᵐ z ∂ρ, 1 / 2 ≤ r z) (h : (∫ z, k z ∂ρ) ≤ 1 / 8) :
    1 / 8 ≤ loss ρ k r := by
  have he : (∫ _ : Z, (1 / 2 : ℝ) ∂ρ) ≤
      ∫ z, 2 * (√(k z) - √(r z)) ^ 2 + 2 * k z ∂ρ := by
    apply integral_mono_ae (integrable_const _) (finite (by fun_prop))
    filter_upwards [hlo] with z hz
    have hp : 0 ≤ r z := by linarith
    exact hz.trans (by rw [← neg_sub (√(r z)), neg_sq]; exact root_sub hp (hpos z))
  rw [integral_add (finite (by fun_prop)) (finite (by fun_prop)), integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul] at he
  unfold loss
  linarith only [h, he]

private theorem direct (hv : Continuous v) (hk : Continuous k) (hr : Continuous r)
    (hpos : ∀ z, 0 ≤ k z) (hu : ∀ᵐ z ∂ρ, r z ∈ Set.Icc (1 / 2) 2) :
    (∫ z, v z * k z ∂ρ) ^ 2 ≤
      (2 * weighted ρ v k r + 4 * ∫ z, v z ^ 2 ∂ρ) * ∫ z, k z ∂ρ := by
  have h := sq_integral_mul_le (ρ := ρ) (hv.mul hk.sqrt) hk.sqrt
  simp only [Pi.mul_apply, mul_assoc, ← sq, Real.sq_sqrt (hpos _), mul_pow] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg hpos)
  unfold weighted
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    (finite (by fun_prop)) (finite (by fun_prop))]
  apply integral_mono_ae (finite (by fun_prop)) (finite (by fun_prop))
  filter_upwards [hu] with z hz
  have hp : 0 ≤ r z := by linarith [hz.1]
  have hb : k z ≤ 2 * (√(k z) - √(r z)) ^ 2 + 4 :=
    (root_sub (hpos z) hp).trans (by linarith [hz.2])
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (v z))]

private theorem discrepancy (hv : Continuous v) (hk : Continuous k) (hr : Continuous r)
    (hpos : ∀ z, 0 ≤ k z) (hu : ∀ᵐ z ∂ρ, r z ∈ Set.Icc (1 / 2) 2) :
    ((∫ z, v z * k z ∂ρ) - ∫ z, v z * r z ∂ρ) ^ 2 ≤
      weighted ρ v k r * (2 * (∫ z, k z ∂ρ) + 4) := by
  have h := sq_integral_mul_le (ρ := ρ) (hv.mul (hk.sqrt.sub hr.sqrt)) (hk.sqrt.add hr.sqrt)
  have eq : (∫ z, v z * k z ∂ρ) - (∫ z, v z * r z ∂ρ) =
      ∫ z, v z * (√(k z) - √(r z)) * (√(k z) + √(r z)) ∂ρ := by
    rw [← integral_sub (finite (by fun_prop)) (finite (by fun_prop))]
    apply integral_congr_ae
    filter_upwards [hu] with z hz
    have hp : 0 ≤ r z := by linarith [hz.1]
    rw [mul_assoc, mul_comm (_ - _) (_ + _), ← sq_sub_sq, Real.sq_sqrt (hpos z),
      Real.sq_sqrt hp, mul_sub]
  rw [eq]
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, mul_pow] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (integral_nonneg fun _ => by positivity)
  have hj : (∫ z, (√(k z) + √(r z)) ^ 2 ∂ρ) ≤ ∫ z, 2 * k z + 4 ∂ρ := by
    apply integral_mono_ae (finite (by fun_prop)) (finite (by fun_prop))
    filter_upwards [hu] with z hz
    have hp : 0 ≤ r z := by linarith [hz.1]
    nlinarith only [Real.sq_sqrt (hpos z), Real.sq_sqrt hp,
      sq_nonneg (√(k z) - √(r z)), hz.2]
  rwa [integral_add (finite (by fun_prop)) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hj

/-- Pointwise Fisher comparison. The two error terms can both be
integrated using only the square-root loss at each input. -/
theorem point (hv : Continuous v) (hk : Continuous k) (hr : Continuous r)
    (hpos : ∀ z, 0 ≤ k z) (hu : ∀ᵐ z ∂ρ, r z ∈ Set.Icc (1 / 2) 2) :
    (∫ z, v z * k z ∂ρ) ^ 2 / (∫ z, k z ∂ρ) ≤
      16 * (∫ z, v z * r z ∂ρ) ^ 2 + 68 * weighted ρ v k r +
      32 * (∫ z, v z ^ 2 ∂ρ) * loss ρ k r := by
  have hw : 0 ≤ weighted ρ v k r := integral_nonneg fun _ => by positivity
  have hv' : 0 ≤ ∫ z, v z ^ 2 ∂ρ := integral_nonneg fun _ => sq_nonneg _
  have hl := loss_nonneg ρ k r
  rcases (integral_nonneg (μ := ρ) (f := k) hpos).eq_or_lt with he | he
  · rw [← he, div_zero]
    positivity
  rcases le_total (∫ z, k z ∂ρ) (1 / 8) with hm | hm
  · have he' := (div_le_iff₀ he).mpr (direct hv hk hr hpos hu)
    have hp := low hk hr hpos (hu.mono fun _ hz => hz.1) hm
    linarith only [he', hw, mul_le_mul_of_nonneg_left hp hv', sq_nonneg (∫ z, v z * r z ∂ρ)]
  apply (div_le_iff₀ he).mpr
  have hr' := sq_nonneg (∫ z, v z * r z ∂ρ)
  have hd := discrepancy hv hk hr hpos hu
  linarith only [hd, sq_nonneg ((∫ z, v z * k z ∂ρ) - 2 * ∫ z, v z * r z ∂ρ),
    mul_le_mul_of_nonneg_right hm hr', mul_le_mul_of_nonneg_right hm hw,
    mul_nonneg (mul_nonneg hv' hl) he.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
