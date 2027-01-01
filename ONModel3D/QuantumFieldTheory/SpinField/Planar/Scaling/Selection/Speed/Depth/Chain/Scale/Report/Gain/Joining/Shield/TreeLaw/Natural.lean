module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Certificate

/-! An upper stop has the same original name for all choices of
prefix length. In particular the stationary comparison for this
half of the list needs no finer magnetic coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical.Window

variable {m j k : ℕ} {L : Experiment.Layout m} {Λ : Finset Site}
    {R : Experiment.Layout m}

attribute [local instance 2000] indexDecidable stopDecidable

theorem mem_chosen {z : ↥L.nodes} (h : Experiment.Extends L R k) (S : Finset R.Index) :
    Sum.inr z ∈ chosen h S ↔ place h z ∈ S := by
  constructor
  · intro he
    obtain ⟨i,hi,he⟩ := mem_image.mp he
    rw [← Sum.inr.inj he]
    exact (select_iff h S i).mp hi
  exact fun hz => mem_image.mpr ⟨z,(select_iff h S z).mpr hz,rfl⟩

theorem natural (L : Experiment.Layout m) (Λ : Finset Site) (ht : j < k)
    (S : Finset ((region L Λ).grow (k+1)).Index) :
    chosen (L.embedding j) (chosen (L := region (L.grow (j+1)) Λ) (bridge L Λ ht) S) =
      chosen (L := region L Λ) ((region L Λ).embedding k) S := by
  refine Finset.ext fun x => ?_
  cases x with
  | inl w =>
    constructor
    · intro hx
      obtain ⟨_,_,he⟩ := mem_image.mp hx
      cases he
    intro hx
    obtain ⟨_,_,he⟩ := mem_image.mp hx
    cases he
  | inr z =>
    refine (mem_chosen (L.embedding j) _ (z := z)).trans ?_
    refine (mem_chosen (L := region (L.grow (j+1)) Λ) (bridge L Λ ht)
      S (z := (L.embedding j).embed z)).trans ?_
    refine Iff.trans ?_ (mem_chosen (L := region L Λ) ((region L Λ).embedding k)
      S (z := z)).symm
    have he : (bridge L Λ ht).embed ((L.embedding j).embed z) =
        ((region L Λ).embedding k).embed z :=
      Subtype.ext (Prod.ext (by change k-j-1+1+(j+1+z.val.1) = k+1+z.val.1; omega) rfl)
    simp only [place,he]

end Physical.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
