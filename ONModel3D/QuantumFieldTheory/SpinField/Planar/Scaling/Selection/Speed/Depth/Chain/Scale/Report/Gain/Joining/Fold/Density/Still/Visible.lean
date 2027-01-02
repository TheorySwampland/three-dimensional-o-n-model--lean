module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Select

/-! The selected rings alone are charged to the panel. No condition on the deleted rings relative to the hole is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still

open Finset PowerSeries WordJet TreeJet Critical Reference
open Meet.Reading (project)
open Meet.Erase (inputs)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] {m j k g N : ℕ} {K : Channel (width m) A}
    {Y : Signal.Mark → ℕ × Finset Site} {mark : Fin 2 → A → ℝ}
    {w : List Signal.Mark} {S : Finset Site} {U : Set Site}
    {B r ε δ : ℝ}

local notation "Y₀" => Survey.shell m g (Survey.thickness 4 j)

def selected_bundle (h : Survey.sites K Y₀ w ⊆ S) (hr : Expense.Record K g j w)
    (E : Finset (Survey.Index w))
    (hl : ∀ i ∈ E, (↑(inputs K ((Y₀) (w.get i)).2 ((Y₀) (w.get i)).1) : Set Site) ⊆ Uᶜ)
    (hN : 1 ≤ N) :
    Entry.Bundle K j (j*Entry.cost N j) Uᶜ (selected h E) := by
  have he : Entry.cost 1 j ≤ Entry.cost N j := by
    unfold Entry.cost
    exact Nat.pow_le_pow_right (by have := hr.large'; omega) (by omega)
  have hc : Fintype.card ↥E ≤ j := by
    rw [Fintype.card_coe]
    exact (card_le_univ E).trans (by simpa [Survey.Index] using hr.parcel.count)
  have hf : Entry.Family K j (Entry.cost N j) S Uᶜ
      (fun i : ↥E => (Y₀) (w.get i.val)) := by
    refine ⟨?_,?_⟩
    · intro i
      have hs := hr.single i.val
      exact ⟨hs.depth,hs.card.trans he,hs.within.trans h,hl i.val i.property⟩
    exact fun i t hne => hr.parcel.remote hr.interior hr.base hr.positive i.val t.val
      (fun ht => hne (Subtype.ext ht.symm))
  exact hf.bundle (Nat.mul_le_mul_right _ hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still
end
