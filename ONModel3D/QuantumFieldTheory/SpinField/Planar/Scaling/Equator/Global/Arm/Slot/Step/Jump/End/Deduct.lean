module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.End.Cap
import Mathlib.Tactic.Linarith

/-! # The common lower bound for both strip ends -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.End

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Corner TwoSided Inner.Polygon

variable {S : Finset Sweep.Site → ℝ} {b R c y : ℝ} {f : ℝ → ℝ}

theorem left (hs : StripEntropy S b) (hR : 0 < R) (hf : Measurable f)
    (hb : ∀ y ∈ Ioo 0 (4*R), |f y| ≤ 5*R/8)
    (hl : ∃ c, ∀ y ∈ Ioo (0:ℝ) R, f y = c) :
    fee S R ≤ ∫ y in Ioo 0 (R/2), rootCost S (Shoulder.Corner.front (4*R) f) (Complex.mk (-f y) (-y)) := by
  obtain ⟨c,hc⟩ := hl
  refine setIntegral_mono_on (integrable_read hs.site _ _ _)
    ((integrable_front hs.site _ hf).mono_set (Ioo_subset_Ioo_right (by linarith)))
    measurableSet_Ioo (fun y hy => read_le hs hf hb hc ?_)
  exact Ioo_subset_Ioo_right (half_le_self hR.le) hy

theorem right (hs : StripEntropy S b) (hφ : Inner.FlipInvariant S) (hR : 0 < R)
    (hf : Measurable f) (hb : ∀ y ∈ Ioo 0 (4*R), |f y| ≤ 5*R/8)
    (hr : ∃ c, ∀ y ∈ Ioo (3*R) (4*R), f y = c) :
    fee S R ≤ ∫ y in Ioo (7*R/2) (4*R),
      rootCost S (Shoulder.Corner.front (4*R) f) (Complex.mk (-f y) (-y)) := by
  let g := fun y => f (4*R-y)
  have hg : Measurable g := hf.comp (measurable_const.sub measurable_id')
  obtain ⟨c,hc⟩ := hr
  have hb' (y : ℝ) (hy : y ∈ Ioo 0 (4*R)) : |g y| ≤ 5*R/8 :=
    hb _ ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
  have hc' (y : ℝ) (hy : y ∈ Ioo 0 R) : g y = c :=
    hc _ ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
  refine (left hs hR hg hb' ⟨c,hc'⟩).trans_eq ?_
  have ht := intervalIntegral.integral_comp_sub_left (a := 0) (b := R/2)
    (fun y => rootCost S (Shoulder.Corner.front (4*R) f) (Complex.mk (-f y) (-y))) (4*R)
  rw [sub_zero,show 4*R - R/2 = 7*R/2 by linarith,
    intervalIntegral.integral_of_le (half_pos hR).le,
    intervalIntegral.integral_of_le (show 7*R/2 ≤ 4*R by linarith)] at ht
  simp only [setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact (integral_congr_ae (.of_forall (reflect hφ f R))).trans ht

theorem deduct (hs : StripEntropy S b) (hφ : Inner.FlipInvariant S) (hR : 0 < R)
    (hf : Measurable f) (hb : ∀ y ∈ Ioo 0 (4*R), |f y| ≤ 5*R/8)
    (hl : ∃ c, ∀ y ∈ Ioo (0:ℝ) R, f y = c)
    (hr : ∃ c, ∀ y ∈ Ioo (3*R) (4*R), f y = c) :
    2 * fee S R ≤ (∫ y in Ioo 0 (R/2),
      rootCost S (Shoulder.Corner.front (4*R) f) (Complex.mk (-f y) (-y))) +
      ∫ y in Ioo (7*R/2) (4*R), rootCost S (Shoulder.Corner.front (4*R) f) (Complex.mk (-f y) (-y)) := by
  rw [two_mul]
  exact add_le_add (left hs hR hf hb hl) (right hs hφ hR hf hb hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.End
end
