module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Later

/-! After each exact elimination the retained variables are precisely
those needed at that height plus any earlier stops. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical.TreeLaw

attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {B Ω : Type} {m : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

variable [Fintype B] (q : Law B) (K : Rules B m) (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    (g : (↥A → B) → ℝ)

theorem later_uses (j : ℕ) : Ordered.Uses (registers A j) (later q K ha g j) := by
  unfold later
  apply front
  · rintro ⟨⟨_|l,v⟩,hv⟩ hi x y he
    · rfl
    refine congrArg (K l v) (funext fun d => he ⟨(l,L.down l v d),L.closed l v hv d⟩ ?_)
    have hh := child_live (d := d) (mem_filter.mp hi).1
      (show daughter L ⟨(l+1,v),hv⟩ d = .inr ⟨(l,L.down l v d),L.closed l v hv d⟩ from rfl)
    have ht : j < l+1 := (mem_filter.mp hi).2
    rcases (show j ≤ l by omega).eq_or_lt with rfl|h
    · exact mem_union_right _ (mem_filter.mpr ⟨hh,Or.inl rfl⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hh,h⟩)
  intro x y he
  refine congrArg g (funext fun i => he _ ?_)
  let a := (ha i.val i.property).choose
  have hh : Sum.inr a ∈ A := by
    rw [show Sum.inr a = i.val from (ha i.val i.property).choose_spec.symm]
    exact i.property
  rcases lt_trichotomy j a.val.1 with h|h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨first_live hh,h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨first_live hh,Or.inl h.symm⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨first_live hh,Or.inr ⟨h,hh⟩⟩)

theorem later_end (j : ℕ) (hj : ∀ i ∈ live A, i.val.1 ≤ j) (x : ↥L.nodes → B) :
    later q K ha g j x = g (stops A ha x) := by
  have he : future A j = ∅ :=
    eq_empty_of_forall_notMem fun i hi =>
      (not_lt.mpr (hj i (mem_filter.mp hi).1)) (mem_filter.mp hi).2
  rw [later,he,Ordered.eval_empty]
  rfl

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
