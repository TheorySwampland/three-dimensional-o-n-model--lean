module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.UnitMoment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Inner

/-! Compute the common diagonal shell moment directly from the radial
cutoff. This normalization does not use a mixed stress kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace WardFlux.Single

open QFTInfra.CFT Insertion.Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B t : ℝ}

open Stress.Geometry

private def cutoff (s : ℝ) := (1 - innerGate s) * (1 - innerGate (-s))

private theorem inner_nonpos {s : ℝ} (hs : s ≤ 1) : innerGate s = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)

private theorem inner_large {s : ℝ} (hs : 2 ≤ s) : innerGate s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ s-1)

private theorem cutoff_smooth : ContDiff ℝ ∞ cutoff :=
  (contDiff_const.sub innerGate_smooth).mul
    (contDiff_const.sub (innerGate_smooth.comp contDiff_id.neg))

private theorem cutoff_inner (r : ℝ) (hr : |r| ≤ 1) : cutoff r = 1 := by
  rw [cutoff, inner_nonpos ((le_abs_self _).trans hr),
    inner_nonpos ((neg_le_abs _).trans hr)]
  ring

private theorem cutoff_outer (r : ℝ) (hr : 4 ≤ |r|) : cutoff r = 0 := by
  rw [cutoff]
  rcases le_abs.mp hr with h | h
  · rw [inner_large (by linarith : 2 ≤ r), sub_self, zero_mul]
  rw [inner_large (by linarith : 2 ≤ -r), sub_self, mul_zero]

private theorem cutoff_deriv (u : Point 2) :
    deriv cutoff (radius u ^ 2) = -deriv innerGate (radius u ^ 2) := by
  have he : cutoff =ᶠ[𝓝 (radius u ^ 2)] fun s => 1 - innerGate s := by
    filter_upwards [lt_mem_nhds (show -(1:ℝ) < radius u ^ 2 from by
      linarith [sq_nonneg (radius u)])] with s hs
    rw [cutoff, inner_nonpos (by linarith : -s ≤ 1), sub_zero, mul_one]
  rw [he.deriv_eq, deriv_const_sub]

private theorem shellProfile_identity (Δ : ℝ) (u : Point 2) :
    shellProfile Δ (radius u) * radius u ^ 2 =
      Δ / (4 * Real.pi) * (2 * deriv cutoff (radius u ^ 2) / radius u) := by
  rw [shellProfile, cutoff_deriv]
  by_cases h : radius u = 0
  · simp [h]
  field_simp
  ring

private theorem shellProfile_polar (Δ : ℝ) :
    Integrable (fun u : Point 2 => shellProfile Δ (radius u) * radius u ^ 2) ∧
    (∫ u : Point 2, shellProfile Δ (radius u) * radius u ^ 2) = -Δ := by
  simp only [shellProfile_identity]
  refine ⟨(StressTensor.Charge.polar_integrable cutoff_smooth cutoff_inner cutoff_outer).const_mul _, ?_⟩
  erw [integral_const_mul, StressTensor.Charge.polar cutoff_smooth cutoff_inner cutoff_outer]
  field_simp

private theorem shellProfile_coordinate (Δ : ℝ) (a : Fin 3) :
    Integrable (fun u : Point 2 => shellProfile Δ (radius u) * u a * u a) := by
  have hm : Measurable (fun u : Point 2 => shellProfile Δ (radius u) * u a * u a) := by
    have hd := (innerGate_smooth.continuous_deriv (by simp)).measurable
    have hr := continuous_radius.measurable
    unfold shellProfile
    fun_prop
  refine (shellProfile_polar Δ).1.mono hm.aestronglyMeasurable ?_
  filter_upwards with u
  rw [mul_assoc, ← sq, norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (sq_nonneg (radius u))]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  erw [StressTensor.Charge.Window.radius_square]
  exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)

/-- The normalized diagonal moment, common to all three axes. -/
theorem diagonal (Δ : ℝ) (a : Fin 3) : firstCoefficient Δ a a = Δ/3 := by
  have ht : (∑ b, firstCoefficient Δ b b) = Δ := by
    simp only [firstCoefficient, moment2, Finset.sum_neg_distrib,
      ← integral_finsetSum _ (fun b _ => shellProfile_coordinate Δ b)]
    have he (u : Point 2) : (∑ b, shellProfile Δ (radius u) * u b * u b) =
        shellProfile Δ (radius u) * radius u ^ 2 := by
      erw [StressTensor.Charge.Window.radius_square, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [he, (shellProfile_polar Δ).2, neg_neg]
  simp only [firstCoefficient_diag, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at ht
  rw [firstCoefficient_diag]
  linarith

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
