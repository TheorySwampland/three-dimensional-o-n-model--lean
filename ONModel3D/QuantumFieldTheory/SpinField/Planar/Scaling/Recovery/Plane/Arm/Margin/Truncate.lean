module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Margin.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The retained ratio may be unbounded. Clip it before applying
the unit testing estimate and pay for the discarded part in first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Margin

open Filter MeasureTheory Finset Matrix
open UniqueCFT.Entropy
open Scaling.Equator.Loop.Time.Light
open Scaling.Selection.Network.Eliminate.Origin.Outside.Transfer
open Wave (full restrictBits)
open scoped Real ComplexConjugate Matrix.Norms.L2Operator

variable {α : Type} [DecidableEq α] {F W D : Finset α}
    (μ : ProbabilityMeasure (α → Bool))

private def clip (δ : ℝ) (z : ℂ) : ℂ :=
  if δ * ‖z‖ ≤ 1 then δ • z else 0

private theorem clip_bound {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    ‖clip δ z‖ ≤ 1 := by
  unfold clip
  split
  · next h => rwa [norm_smul,Real.norm_of_nonneg hδ.le]
  · simp

private theorem clip_loss {δ b : ℝ} (hδ : 0 < δ) (hb : |b| ≤ 2) (z : ℂ) :
    ‖z * (b:ℂ) - δ⁻¹ • (clip δ z * (b:ℂ))‖ ≤ 2*δ*‖z‖^2 := by
  unfold clip
  split
  · rw [smul_mul_assoc,inv_smul_smul₀ hδ.ne',sub_self,norm_zero]
    exact mul_nonneg (mul_nonneg zero_le_two hδ.le) (sq_nonneg _)
  · next h =>
      rw [zero_mul,smul_zero,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      have hz : 1 < δ*‖z‖ := lt_of_not_ge h
      exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans
        (by nlinarith only [mul_le_mul_of_nonneg_left hz.le (norm_nonneg z)])

theorem test_bound (hW : W ⊆ D) (x : EuclideanSpace ℂ (Pattern W)) {f : Pattern D → ℝ}
    (hf : ∀ p, |f p| ≤ 2) {δ : ℝ} (hδ : 0 < δ)
    (he : ∀ g : Pattern W → ℂ, (∀ w, ‖g w‖ ≤ 1) →
      ‖∑ p : Pattern D, weight μ p • (g (restrictBits hW p) * (f p : ℂ))‖ ≤ δ^2) :
    ‖inner ℂ (full μ D) (test μ hW x f)‖ ≤ δ + 2*δ*‖x‖^2 := by
  let r := ratio μ x
  let g (w) := clip δ (r w)
  let J (t : Pattern W → ℂ) := ∑ p : Pattern D, weight μ p • (t (restrictBits hW p) * (f p : ℂ))
  have hg : ‖δ⁻¹ • J g‖ ≤ δ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
    exact (mul_le_mul_of_nonneg_left (he g (fun _ => clip_bound hδ _))
      (inv_nonneg.mpr hδ.le)).trans_eq (by rw [sq,inv_mul_cancel_left₀ hδ.ne'])
  have hd : ‖J r - δ⁻¹ • J g‖ ≤ 2*δ*‖x‖^2 := by
    dsimp only [J]
    rw [smul_sum,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ratio_bound μ hW x)
      (mul_nonneg zero_le_two hδ.le))
    rw [mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [smul_comm (δ⁻¹) (weight μ p),← smul_sub,norm_smul,Real.norm_of_nonneg (weight_nonneg μ p)]
    exact (mul_le_mul_of_nonneg_left (clip_loss hδ (hf p) (r (restrictBits hW p)))
      (weight_nonneg μ p)).trans_eq (mul_left_comm _ _ _)
  rw [test_pair]
  change ‖J r‖ ≤ _
  calc
    _ = ‖δ⁻¹ • J g + (J r - δ⁻¹ • J g)‖ := by rw [add_sub_cancel]
    _ ≤ ‖δ⁻¹ • J g‖ + ‖J r - δ⁻¹ • J g‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hg hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Margin
end
