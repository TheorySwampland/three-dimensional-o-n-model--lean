module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Platform.View
public import UniqueCFT.Entropy.Loop.Fillet.Interior
public import UniqueCFT.Entropy.Repair.Motion
import Mathlib.Tactic.Linarith

/-! # Uniform decay far from both corners -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Platform

open Filter MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder Shoulder.Fillet TwoSided

variable {S : Finset Site → ℝ} {M l q H k d e R T : ℝ}
    {f g : ℝ → ℝ → ℝ} {a b c u x y : ℝ}

open Metric Real

private theorem half {C : Set ℂ} {z : ℂ} {b : ℝ} (hs : Submodular S)
    (hm : SiteBound S M) (hc : MeasurableSet C) (a : Circle)
    (ha : ∀ w ∈ Step.halfDisk b, rotation a w + z ∈ C) :
    pressure S C z ≤ pressure S (Step.halfDisk b) 0 := by
  have hi := hc.preimage ((rotation a).continuous.measurable.add_const z)
  have h := pressure_motion (A := (fun w => rotation a w + z) ⁻¹' C) (B := C)
    S a z (fun _ => Iff.rfl) 0
  rw [map_zero,zero_add] at h
  rw [h]
  exact pressure_antitone hs hm (Step.window_halfDisk b).measurable hi (fun w => ha w) 0

theorem interior {b : ℝ} (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (hl : -l+b ≤ x) (hx : x ≤ -b) (hq : 0 ≤ q) (hy : 0 ≤ y) (hh : y+b ≤ H) :
    |cost S k l q H x y| ≤ pressure S (Step.halfDisk b) 0 := by
  let z := Complex.mk x y
  have near (w : ℂ) (hw : ‖w‖ < b) :
      w+z ∈ W l q H ∧ (w+z).re ≤ 0 := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp ((Complex.abs_re_le_norm w).trans_lt hw)
    obtain ⟨h₃,h₄⟩ := abs_lt.mp ((Complex.abs_im_le_norm w).trans_lt hw)
    simp only [z,W,mem_ofPred_eq,Complex.add_re,Complex.add_im,abs_lt]
    exact ⟨⟨by linarith only [hl,h₁],by linarith only [hx,hq,h₂],
      by linarith only [hh,hy,h₃],by linarith only [hh,h₄]⟩,by linarith only [hx,h₂]⟩
  have ht := cut_between hs hm he (window_W l q H) (measurable_roof k y) z
  refine abs_le.mpr ⟨(neg_le_neg ?_).trans ht.1,ht.2.trans ?_⟩
  · refine half hs hm ((measurable_roof _ _).compl.inter (window_W _ _ _).measurable) (-1) ?_
    rintro w ⟨hw,hy'⟩
    have hi : w.im < 0 := hy'
    rw [mem_ball,dist_zero_right] at hw
    rw [show rotation (-1) w = -w by simp [rotation_apply]]
    have hu := near (-w) (by rwa [norm_neg])
    refine ⟨?_,hu.1⟩
    intro hn
    change (-w+z).im < y-max (-w+z).re 0*k at hn
    rw [max_eq_right hu.2,zero_mul,sub_zero,Complex.add_im,Complex.neg_im] at hn
    change -w.im+y < y at hn
    linarith only [hi,hn]
  refine half hs hm ((measurable_roof _ _).inter (window_W _ _ _).measurable) 1 ?_
  rintro w ⟨hw,hy'⟩
  have hi : w.im < 0 := hy'
  rw [mem_ball,dist_zero_right] at hw
  simp only [rotation_apply,Circle.coe_one,one_mul]
  obtain ⟨hu,hp⟩ := near w hw
  refine ⟨?_,hu⟩
  change (w+z).im < y-max (w+z).re 0*k
  rw [max_eq_right hp,zero_mul,sub_zero,Complex.add_im]
  exact add_lt_of_neg_left _ hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Platform
end
