module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Incidence.Definition
public import UniqueCFT.Entropy.Repair.Tie

/-! The two sweeps use the same entropy increments in opposite orders.
The clock need only select a time of contact on the active region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided

variable {S : Finset Sweep.Site → ℝ} {b T H m A B p q : ℝ}
    {f : ℝ → ℝ → ℝ} {mark : ℂ → ℝ} {z : ℂ}

def W (S : Finset Sweep.Site → ℝ) (T H m A B : ℝ) (g : ℝ → ℝ) :=
  ∫ s in Ioo A B, F S T H m s g

def region (H p q : ℝ) (f : ℝ → ℝ → ℝ) :=
  {z : ℂ | z.im ∈ Ioo 0 H ∧ f q z.im < z.re ∧ z.re ≤ f p z.im}

structure Path (H p q : ℝ) (f : ℝ → ℝ → ℝ) (mark : ℂ → ℝ) : Prop where
  le : p ≤ q
  profile : ∀ r ∈ Icc p q, Profile H (f r)
  mono : ∀ r ∈ Icc p q, ∀ s ∈ Icc p q, r ≤ s → ∀ y ∈ Ioo 0 H, f s y ≤ f r y
  measurable : Measurable mark
  inverse : ∀ z ∈ region H p q f, mark z ∈ Icc p q ∧ f (mark z) z.im = z.re

namespace Path

theorem first (h : Path H p q f mark) : Profile H (f p) :=
  h.profile p (left_mem_Icc.mpr h.le)

theorem last (h : Path H p q f mark) : Profile H (f q) :=
  h.profile q (right_mem_Icc.mpr h.le)

theorem order (h : Path H p q f mark) :
    ∀ y ∈ Ioo 0 H, f q y ≤ f p y :=
  h.mono p (left_mem_Icc.mpr h.le) q (right_mem_Icc.mpr h.le) h.le

theorem measurable_region (h : Path H p q f mark) : MeasurableSet (region H p q f) :=
  (Complex.measurable_im measurableSet_Ioo).inter
    ((measurableSet_lt (h.last.1.comp Complex.measurable_im) Complex.measurable_re).inter
      (measurableSet_le Complex.measurable_re (h.first.1.comp Complex.measurable_im)))

theorem union_region (h : Path H p q f mark) (T m A : ℝ) :
    J T H m A (f p) ∪ region H p q f = J T H m A (f q) := by
  ext z
  have h₁ := h.order z.im
  simp only [J,D,U,region,mem_union,mem_ofPred_eq,mem_Ioo] at *
  grind

theorem disjoint (H T m A p q : ℝ) (f : ℝ → ℝ → ℝ) :
    Disjoint (region H p q f) (J T H m A (f p)) := by
  apply disjoint_left.mpr
  intro z hz h
  rcases h with h | h
  · exact hz.1.1.not_ge h.2.1.le
  exact hz.2.2.not_gt h.2.2

end Path

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence
end
