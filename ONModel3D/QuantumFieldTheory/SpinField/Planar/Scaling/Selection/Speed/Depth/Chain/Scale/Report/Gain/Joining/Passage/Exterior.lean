module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Density

/-! Pull back the inner conditional density to any finite experiment
with the prescribed marginal, keeping all outside letters in its record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset Reference Carrier
open Meet.Reading (project)
open scoped Classical

namespace Passage

variable {A X : Type} {V W I : Finset Site}


def partition (hi : I ⊆ V) :
    Trace.Pattern A V ≃ Trace.Pattern A (V \ I) × Trace.Pattern A I where
  toFun x := (project sdiff_subset x,project hi x)
  invFun y j := if h : j.val ∈ I then y.2 ⟨j.val,h⟩
    else y.1 ⟨j.val,mem_sdiff.mpr ⟨j.property,h⟩⟩
  left_inv x := by
    funext j
    by_cases h : j.val ∈ I
    · exact dite_eq_left h
    · exact dite_eq_right h
  right_inv y := by
    apply Prod.ext
    · funext j
      exact dite_eq_right (mem_sdiff.mp j.property).2
    · funext j
      exact dite_eq_left j.property

variable [Fintype A] [MeasurableSpace A] [Fintype X] {p : Letters A}
    {q : X → ℝ} {f : X → Trace.Pattern A V}

def Presents (q : X → ℝ) (f : X → Trace.Pattern A V) (p : Letters A) : Prop :=
  ∀ g : Trace.Pattern A V → ℝ, (∑ x, q x * g (f x)) = ∑ y, entries p V y * g y

variable [MeasurableSingletonClass A]

theorem Presents.crop (h : Presents q f p) (hw : W ⊆ V) :
    Presents q (project hw ∘ f) p :=
  fun g => (h (g ∘ project hw)).trans (Trace.entries_project p hw g)

omit [MeasurableSingletonClass A] in
theorem Presents.atom (h : Presents q f p) {Y : Type} {g : Trace.Pattern A V → Y}
    (hg : Function.Injective g) (y : Trace.Pattern A V) :
    Trace.mass univ q (g ∘ f) (g y) = entries p V y := by
  have ht := h (fun z => if z = y then 1 else 0)
  simpa only [Trace.mass,Function.comp_apply,hg.eq_iff,sum_filter,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,ite_true] using ht

theorem Presents.conditional (h : Presents q f p) (hw : W ⊆ V) (hi : I ⊆ W)
    (y : Trace.Pattern A V) :
    Trace.conditional univ q (project (sdiff_subset.trans hw : W \ I ⊆ V) ∘ f)
      (project (hi.trans hw) ∘ f) (project sdiff_subset (project hw y)) (project (hi.trans hw) y) =
        Carrier.inside p W I (project hw y) := by
  exact congrArg₂ (· / ·) ((h.crop hw).atom (partition hi).injective (project hw y))
    ((h.crop (sdiff_subset.trans hw : W \ I ⊆ V)).atom Function.injective_id
      (project sdiff_subset (project hw y)))

end Passage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
