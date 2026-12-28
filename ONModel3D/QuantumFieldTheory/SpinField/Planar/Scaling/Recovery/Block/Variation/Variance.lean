module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation.Resample
import Mathlib.Tactic.Linarith

/-! Jensen's inequality on the actual cell, with the opposite coordinate fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation

open MeasureTheory Filter
open Compact (Joint)

variable {Ω I : Type} {mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {u : Ω → I} {K F : Ω × Ω → ℝ} {C : ℝ}

theorem square_mean {S : Set Ω} {f : Ω → ℝ} (hf : Integrable f (μ.restrict S))
    (hi : Integrable (fun x => f x ^ 2) (μ.restrict S)) (hs : 0 < μ.real S) :
    ((∫ x in S, f x ∂μ) / μ.real S) ^ 2 ≤ (∫ x in S, f x ^ 2 ∂μ) / μ.real S := by
  let b := (∫ x in S, f x ∂μ) / μ.real S
  have h : (∫ x in S, 2 * b * f x - b ^ 2 ∂μ) ≤ ∫ x in S, f x ^ 2 ∂μ := by
    apply integral_mono ((hf.const_mul _).sub (integrable_const _)) hi
    intro x
    change 2 * b * f x - b ^ 2 ≤ f x ^ 2
    linarith only [sq_nonneg (f x - b)]
  have he : (∫ x in S, f x ∂μ) = b * μ.real S := (div_mul_cancel₀ _ hs.ne').symm
  rw [integral_sub (hf.const_mul _) (integrable_const _),integral_const_mul,
    setIntegral_const,smul_eq_mul,he] at h
  exact (le_div_iff₀ hs).mpr (show b ^ 2 * μ.real S ≤ _ from by linarith only [h])

theorem square_project (μ : Measure Ω) [IsFiniteMeasure μ] (u : Ω → I) (Y : Ω → ℝ)
    (hf : Measurable F) (hv : ∀ p, |F p| ≤ 1) (q : Ω × Ω)
    (hq : 0 < μ.real (cell u (u q.1))) :
    (Y q.2 - project μ u F q)^2 ≤ project μ u (fun p => (Y p.2 - F p)^2) q := by
  let S := cell u (u q.1)
  let f (x : Ω) := F (x,q.2)
  have hm : Measurable f := hf.comp measurable_prodMk_right
  have hi : Integrable f (μ.restrict S) := Integrable.of_bound hm.aestronglyMeasurable 1
    (.of_forall fun _ => (Real.norm_eq_abs _).trans_le (hv _))
  have hx : Integrable (fun x => (Y q.2 - f x)^2) (μ.restrict S) := by
    refine Integrable.of_bound ((measurable_const.sub hm).pow_const 2).aestronglyMeasurable
      ((|Y q.2| + 1)^2) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add le_rfl (hv (x,q.2)))) _
  have ht := square_mean (f := fun x => Y q.2 - f x)
    ((integrable_const _).sub hi) hx hq
  rw [integral_sub (integrable_const _) hi,setIntegral_const,smul_eq_mul,sub_div,
    mul_div_cancel_left₀ _ hq.ne'] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation
