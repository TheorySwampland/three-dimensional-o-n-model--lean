module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Series
public import Mathlib.MeasureTheory.Function.SimpleFunc

/-! Simple readings can be combined without putting a measurable
structure on a space of formal series or on signed forests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal

open MeasureTheory Finset
open scoped Classical

variable {α β γ δ : Type*} [MeasurableSpace α] {f : α → β}

def Simple (f : α → β) : Prop := ∃ F : SimpleFunc α β, f = F

namespace Simple

theorem finite (hf : Simple f) : (Set.range f).Finite := by
  obtain ⟨F,rfl⟩ := hf
  exact F.finite_range

theorem measurable [MeasurableSpace β] (hf : Simple f) : Measurable f := by
  obtain ⟨F,rfl⟩ := hf
  exact F.measurable

theorem of_finite [MeasurableSpace β] [MeasurableSingletonClass β]
    (hf : Measurable f) (he : (Set.range f).Finite) : Simple f :=
  ⟨⟨f,fun x => hf (measurableSet_singleton x),he⟩,rfl⟩

theorem const (b : β) : Simple fun _ : α => b := ⟨SimpleFunc.const α b,rfl⟩

theorem map (g : β → γ) (hf : Simple f) : Simple (fun x => g (f x)) := by
  obtain ⟨F,rfl⟩ := hf
  exact ⟨F.map g,rfl⟩

theorem bind (g : β → α → γ) (hf : Simple f) (hg : ∀ b, Simple (g b)) :
    Simple (fun x => g (f x) x) := by
  obtain ⟨F,rfl⟩ := hf
  choose G hG using hg
  exact ⟨F.bind G,funext fun x => congrFun (hG (F x)) x⟩

theorem pair {g : α → γ} (op : β → γ → δ) (hf : Simple f) (hg : Simple g) :
    Simple (fun x => op (f x) (g x)) :=
  hf.bind (fun b x => op b (g x)) fun b => hg.map (op b)

theorem pi {I : Type*} [Fintype I] {B : I → Type*} {u : α → ∀ i, B i}
    (h : ∀ i, Simple (fun x => u x i)) : Simple u := by
  choose U hU using h
  refine ⟨⟨u,fun y => ?_,?_⟩,rfl⟩
  · have he : u ⁻¹' {y} = ⋂ i, U i ⁻¹' {y i} := by
      ext x
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iInter,funext_iff,
        ← hU]
    rw [he]
    exact MeasurableSet.iInter fun i => (U i).measurableSet_fiber _
  let p := fun v : ∀ i, (U i).range => fun i => (v i).val
  refine (Set.finite_range p).subset ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨fun i => ⟨U i x,(U i).mem_range_self _⟩,funext fun i => (congrFun (hU i) x).symm⟩

theorem prod {I K : Type*} [CommMonoid K] {u : α → I → K}
    (h : ∀ i, Simple fun x => u x i) (w : Multiset I) :
    Simple fun x => (w.map (u x)).prod := by
  induction w using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero,Multiset.prod_zero]
    exact const _
  | cons i w hw =>
    simp only [Multiset.map_cons,Multiset.prod_cons]
    exact pair (· * ·) (h i) hw

theorem sum {I K : Type*} [Fintype I] [AddCommMonoid K] {u : α → I → K}
    (h : ∀ i, Simple fun x => u x i) :
    Simple fun x => ∑ i, u x i :=
  (pi (u := u) h).map fun v => ∑ i, v i

end Simple

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal
end
