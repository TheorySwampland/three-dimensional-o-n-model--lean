module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Path.Definition
import Mathlib.Topology.Order.IntermediateValue

/-! On each horizontal slice an advancing graph determines an inverse clock.
Strict order keeps the mark unique, including on the initial front. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Path

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Incidence (Profile region)

variable {H p q t : ℝ} {f : ℝ → ℝ → ℝ} {z : ℂ}

/-- The profile moves to the left on the active band. -/
structure Motion (H p q : ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  order : p ≤ q
  profile : ∀ t ∈ Icc p q, Profile H (f t)
  continuous : ∀ y ∈ Ioo 0 H, ContinuousOn (fun t => f t y) (Icc p q)
  strict : ∀ y ∈ Ioo 0 H, StrictAntiOn (fun t => f t y) (Icc p q)

open Classical in
def clock (H p q : ℝ) (f : ℝ → ℝ → ℝ) (z : ℂ) : ℝ :=
  if h : z ∈ region H p q f ∧ ∃ t ∈ Icc p q, f t z.im = z.re then h.2.choose else 0

namespace Motion

variable (h : Motion H p q f)
include h

theorem region_iff (hy : z.im ∈ Ioo 0 H) (ht : t ∈ Icc p q) (he : f t z.im = z.re) :
    z ∈ region H p q f ↔ t < q := by
  change (_ ∧ f q z.im < z.re ∧ z.re ≤ f p z.im) ↔ _
  rw [← he,and_iff_right hy,and_iff_left
    ((h.strict _ hy).antitoneOn (left_mem_Icc.mpr h.order) ht ht.1)]
  exact (h.strict _ hy).lt_iff_gt (right_mem_Icc.mpr h.order) ht

theorem hit (hz : z ∈ region H p q f) :
    clock H p q f z ∈ Icc p q ∧ f (clock H p q f z) z.im = z.re := by
  have hx : ∃ t ∈ Icc p q, f t z.im = z.re :=
    intermediate_value_Icc' h.order (h.continuous z.im hz.1) ⟨hz.2.1.le,hz.2.2⟩
  rw [clock,dite_eq_left (And.intro hz hx)]
  exact hx.choose_spec

theorem clock_eq (hz : z ∈ region H p q f) (ht : t ∈ Icc p q) (he : f t z.im = z.re) :
    clock H p q f z = t :=
  (h.strict _ hz.1).injOn (h.hit hz).1 ht ((h.hit hz).2.trans he.symm)

theorem measurable_region : MeasurableSet (region H p q f) :=
  (Complex.measurable_im measurableSet_Ioo).inter
    ((measurableSet_lt ((h.profile q (right_mem_Icc.mpr h.order)).1.comp
      Complex.measurable_im) Complex.measurable_re).inter
      (measurableSet_le Complex.measurable_re
        ((h.profile p (left_mem_Icc.mpr h.order)).1.comp Complex.measurable_im)))

theorem measurable_clock : Measurable (clock H p q f) := by
  apply measurable_of_Iio
  intro u
  have hi : MeasurableSet {z ∈ region H p q f | clock H p q f z < u} := by
    rcases le_or_gt u p with hu|hu
    · rw [show {z ∈ region H p q f | clock H p q f z < u} = ∅ from
        eq_empty_of_forall_notMem fun _ hz => (hu.trans (h.hit hz.1).1.1).not_gt hz.2]
      exact MeasurableSet.empty
    rcases lt_or_ge q u with hq|hq
    · rw [show {z ∈ region H p q f | clock H p q f z < u} = region H p q f by
        ext z
        exact ⟨And.left,fun hz => ⟨hz,(h.hit hz).1.2.trans_lt hq⟩⟩]
      exact h.measurable_region
    have he : {z ∈ region H p q f | clock H p q f z < u} =
        region H p q f ∩ {z | f u z.im < z.re} := by
      ext z
      refine and_congr_right fun hz => ?_
      change clock H p q f z < u ↔ f u z.im < z.re
      rw [← (h.hit hz).2]
      exact ((h.strict _ hz.1).lt_iff_gt ⟨hu.le,hq⟩ (h.hit hz).1).symm
    rw [he]
    exact h.measurable_region.inter
      (measurableSet_lt ((h.profile _ ⟨hu.le,hq⟩).1.comp Complex.measurable_im)
        Complex.measurable_re)
  have he : clock H p q f ⁻¹' Iio u =
      {z ∈ region H p q f | clock H p q f z < u} ∪ ((region H p q f)ᶜ ∩ {z | (0:ℝ) < u}) := by
    ext z
    by_cases hz : z ∈ region H p q f
    · simp [hz]
    simp [hz,clock]
  rw [he]
  exact hi.union (h.measurable_region.compl.inter (MeasurableSet.const (0 < u)))

theorem path : Incidence.Path H p q f (clock H p q f) :=
  ⟨h.order,h.profile,fun _ hr _ hs hrs _ hy =>
    h.strict _ hy |>.antitoneOn hr hs hrs,h.measurable_clock,fun _ hz => h.hit hz⟩

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Path
end
