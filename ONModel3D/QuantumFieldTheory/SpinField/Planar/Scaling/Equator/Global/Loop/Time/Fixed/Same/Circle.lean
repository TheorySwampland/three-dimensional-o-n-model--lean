module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Same.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Turn
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Pi.Bounds

/-! A moving convex pair is bounded by the equal-radius force.
The bound includes every interior split of the total angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Same

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Fillet (UnitForce)
open Potential.Slide (splitForce)

variable {S : Finset Sweep.Site → ℝ} {M a b r X u : ℝ}

theorem circle (hf : Inner.FlipInvariant S) (hr : 0 < r)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 1/2) : CircleLaw S r a b :=
  ⟨fun _ h => Turn.arc S hr ha hb hab h,fun _ h => Turn.ray hf hr ha hb hab h⟩

theorem force_bound (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hi : UnitForce S (1/2)) (hr : 0 < r) (hX : r ≤ X)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 1/4) :
    |force S r X a b| ≤ Radial.equalForce S (log r) (1/4) (1/4) := by
  have h₁ : a ∈ Ioc (0:ℝ) (1/2) := ⟨ha,by linarith only [hb,hab]⟩
  have h₂ : b ∈ Ioo (0:ℝ) π := ⟨hb,by linarith only [ha,hab,pi_gt_three]⟩
  have h₃ : a+b ≤ 1/2 := by linarith only [hab]
  obtain ⟨hd,he⟩ := identity hs hf hi hr ha hb h₃ (circle hf hr ha hb h₃)
  have hj := reading_integrable hs hi hr h₁ h₂ hX hd
  have hl := (hi _ hr _ h₁).1
  have ho := (Radial.force_ordered hs hf hi (le_refl (1/4:ℝ)) (log r)).mono
    a b _ _ ha.le (by linarith only [hb,hab]) le_rfl hb.le
    (by linarith only [ha,hab]) le_rfl
  rw [Radial.equalForce,exp_log hr,← he] at ho
  have hn : 0 ≤ force S r X a b :=
    integral_nonneg fun _ => sub_nonneg.mpr (above hs _ _ _ _ _)
  rw [abs_of_nonneg hn]
  exact le_trans (integral_mono (hj.sub hl) (hd.sub hl)
    (fun y => sub_le_sub (below hs h₂ hX a y) le_rfl)) ho

theorem split_integrable (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hi : UnitForce S (1/2)) (hr : 0 < r) (hX : r ≤ X)
    (hu : u ∈ Ioc (0:ℝ) (1/4)) :
    IntervalIntegrable (splitForce (force S r X) u) volume 0 1 := by
  have hm : Measurable (splitForce (force S r X) u) :=
    measurable_force S measurable_const measurable_const (measurable_const.mul measurable_id')
      (measurable_const.mul (measurable_const.sub measurable_id'))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    integrableOn_Ioc_iff_integrableOn_Ioo]
  refine Integrable.of_bound hm.aestronglyMeasurable
    (Radial.equalForce S (log r) (1/4) (1/4)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s h
  rw [Real.norm_eq_abs]
  exact force_bound hs hf hi hr hX (mul_pos hu.1 h.1)
    (mul_pos hu.1 (sub_pos.mpr h.2)) (by rw [← mul_add,add_sub_cancel,mul_one]; exact hu.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Same
end
