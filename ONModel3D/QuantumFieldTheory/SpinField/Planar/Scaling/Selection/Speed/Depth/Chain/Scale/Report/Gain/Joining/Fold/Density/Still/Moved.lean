module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Visible
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the vacant slot of the deleted leg for a new concentric prediction. Its input must be disjoint only from the retained gates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still

open Critical Reference TreeJet Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Erase (inputs)
open scoped Classical

variable {A : Type} [Fintype A] {m g j : ℕ} {K : Channel (width m) A}
    {w : List Signal.Mark} {S : Finset Site} {U : Set Site} {V : Entry.Ring}
local notation "Y" => Survey.shell m g (Survey.thickness 4 j)

set_option maxHeartbeats 1000000 in
def moved (h : Survey.sites K Y w ⊆ S) (hr : Expense.Record K g j w)
    (E : Finset (Survey.Index w))
    (hl : ∀ i ∈ E, (↑(inputs K ((Y) (w.get i)).2 ((Y) (w.get i)).1) : Set Site) ⊆ Uᶜ)
    (hE : E.card+1 ≤ j)
    (hv : Entry.Single K j (Entry.cost 1 j) S Uᶜ V)
    (hd : ∀ i ∈ E, Disjoint (Entry.support K ((Y) (w.get i))) (Entry.support K V)) :
    Entry.Bundle K j (j*Entry.cost 1 j) Uᶜ
      ((selected h E).join (Entry.sample K V hv.within)) := by
  let D : Set Site := ↑(Entry.support K V)
  have hf : Entry.Family K j (Entry.cost 1 j) S (Uᶜ \ D)
      (fun i : ↥E => (Y) (w.get i.val)) := by
    refine ⟨?_,?_⟩
    · intro i
      have hs := hr.single i.val
      refine ⟨hs.depth,hs.card,hs.within.trans h,fun _ hx => ?_⟩
      exact ⟨hl i.val i.property hx,
        fun hy => Finset.disjoint_left.mp (hd i.val i.property) hx hy⟩
    exact fun i t hne => hr.parcel.remote hr.interior hr.base hr.positive i.val t.val
      (fun ht => hne (Subtype.ext ht.symm))
  have ha : Entry.Single K j (Entry.cost 1 j) S D V :=
    ⟨hv.depth,hv.card,hv.within,Set.Subset.refl _⟩
  have he : Fintype.card ↥E * Entry.cost 1 j + Entry.cost 1 j ≤ j*Entry.cost 1 j := by
    rw [Fintype.card_coe,← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hE
  exact ((hf.bundle le_rfl).join ha.bundle (Set.disjoint_left.mpr fun _ hx hy => hx.2 hy)).mono
    (Set.union_subset Set.sdiff_subset hv.localize) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still
end
