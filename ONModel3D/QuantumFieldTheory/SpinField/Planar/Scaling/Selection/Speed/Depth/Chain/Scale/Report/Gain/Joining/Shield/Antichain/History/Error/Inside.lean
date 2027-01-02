module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Support

/-! Every selected node has a descendant on the first measured row. Distinct nodes of a stopping antichain can therefore be counted in its fixed inner box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Finite

open Finset MeasureTheory
open scoped Classical
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {B : Type} {m s N : ℕ} {L : Experiment.Layout m} {A : Finset L.Index}

theorem has_first {i : L.Index} {j : ℕ} {v : Site}
    (h : (j,v) ∈ L.nodes) (hi : Sum.inr ⟨(j,v),h⟩ ∈ below L i) :
    ∃ z : ↥L.leaf, Sum.inr (first L z) ∈ below L i := by
  induction j generalizing v with
  | zero => exact ⟨⟨v,(L.base v).mp h⟩,hi⟩
  | succ j ih =>
    let a : ↥(box m) := ⟨0,by simp [box,Fintype.mem_piFinset]⟩
    exact ih (L.closed j v h a) (below_closed L i ⟨(j+1,v),h⟩ hi a)

theorem interior_card (ha : ∀ i ∈ A, ∃ z, i = Sum.inr z)
    (hd : (A : Set L.Index).Pairwise fun x y => Disjoint (below L x) (below L y))
    (hi : Stationary.Interior A s) :
    A.card ≤ (box s).card := by
  have hex (i : ↥A) : ∃ z : ↥L.leaf, Sum.inr (first L z) ∈ below L i.val := by
    obtain ⟨⟨⟨j,v⟩,h⟩,he⟩ := ha _ i.property
    rw [he]
    exact has_first h (below_self ..)
  choose z hz using hex
  let f : ↥A → ↥(box s) := fun i =>
    ⟨(z i).val,hi (z i) ((live_iff _ _).mpr ⟨i.val,i.property,hz i⟩)⟩
  have hf : Function.Injective f := by
    intro i j he
    have hv : z i = z j := Subtype.ext (congrArg (fun x : ↥(box s) => x.val) he)
    apply Subtype.ext
    by_contra hn
    exact disjoint_left.mp (hd i.property j.property hn) (hz i) (hv.symm ▸ hz j)
  simpa using Fintype.card_le_of_injective f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Finite
end
