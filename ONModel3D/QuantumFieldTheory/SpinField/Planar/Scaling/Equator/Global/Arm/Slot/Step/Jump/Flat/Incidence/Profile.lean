module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Incidence.Reading
import Mathlib.Tactic.Linarith

/-! A finite list of supporting lines gives a bounded, untied front.
Only the values strictly between the two end levels enter the price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Inner.Polygon Shoulder.Corner

variable {S : Finset Sweep.Site → ℝ} {b T H m A : ℝ} {f : ℝ → ℝ}

theorem Profile.const (H c : ℝ) : Profile H (fun _ => c) := by
  refine ⟨measurable_const,{(c,0)},fun _ _ => ⟨_,Finset.mem_singleton_self _,?_⟩⟩
  simp

theorem Profile.affine (H c d : ℝ) : Profile H (fun y => c+d*y) :=
  ⟨measurable_const.add (measurable_const.mul measurable_id'),{(c,d)},
    fun _ _ => ⟨_,Finset.mem_singleton_self _,rfl⟩⟩

theorem Profile.bound (hf : Profile H f) : ∃ B, ∀ y ∈ Ioo 0 H, |f y| ≤ B := by
  obtain ⟨P,hp⟩ := hf.2
  let cost := fun p : ℝ × ℝ => |p.1| + |p.2| * |H|
  obtain ⟨K,hK⟩ := ((P.finite_toSet).image cost).bddAbove
  refine ⟨K,fun y hy => ?_⟩
  obtain ⟨p,hp',he⟩ := hp y hy
  rw [he]
  refine (abs_add_le _ _).trans (le_trans ?_ (hK (mem_image_of_mem cost hp')))
  rw [abs_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((abs_of_pos hy.1).le.trans (hy.2.le.trans (le_abs_self _))) (abs_nonneg _))

theorem Profile.untied (hf : Profile H f) : UntiedFront H f := by
  obtain ⟨P,hp⟩ := hf.2
  filter_upwards with y
  let z := Complex.mk (-f y) (-y)
  have ha : ∀ᵐ a ∂orientation, ∀ p : ↥P, ∀ i : Sweep.Site, i ≠ 0 →
      (z + rotation a (embed i)).re - p.val.2 * (z + rotation a (embed i)).im ≠ -p.val.1 := by
    refine ae_all_iff.mpr fun p => ?_
    filter_upwards [ae_avoid_line z 1 (-p.val.2) (-p.val.1) (.inl one_ne_zero)] with a h i hi
    simpa only [one_mul,neg_mul,sub_eq_add_neg] using h i hi
  filter_upwards [ha] with a h i hi
  intro w hw he
  obtain ⟨p,hp',he'⟩ := hp _ hw
  apply h ⟨p,hp'⟩ i hi
  change w.re - p.2 * w.im = -p.1
  rw [he,he']
  ring

theorem Profile.total (hs : StripEntropy S b) (hH : 0 < H) (hf : Profile H f) :
    (∫ y in Ioo (0:ℝ) H, rootCost S (front H f) (Complex.mk (-f y) (-y))) = stripRate S H :=
  front_integral hs hH hf.1 hf.bound hf.untied

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence
end
