module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Channel

/-! Place the original exterior reports in the auxiliary panel budget without resampling their weights. -/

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

def bundle_of (h : Survey.sites K Y w ⊆ S)
    (hf : Entry.Family K j (Entry.cost N j) S Uᶜ
      (fun i : Survey.Index w => Y (w.get i))) (hc : w.length ≤ j) :
    Entry.Bundle K j (j*Entry.cost N j) Uᶜ (channel h) := by
  have he : Fintype.card (Survey.Index w) ≤ j := by simpa [Survey.Index] using hc
  exact hf.bundle (Nat.mul_le_mul_right _ he)

local notation "Y₀" => Survey.shell m g (Survey.thickness 4 j)

def bundle (h : Survey.sites K Y₀ w ⊆ S) (hr : Expense.Record K g j w)
    (hl : ∀ i : Survey.Index w,
      (↑(inputs K ((Y₀) (w.get i)).2 ((Y₀) (w.get i)).1) : Set Site) ⊆ Uᶜ)
    (hN : 1 ≤ N) :
    Entry.Bundle K j (j*Entry.cost N j) Uᶜ (channel h) := by
  have he : Entry.cost 1 j ≤ Entry.cost N j := by
    unfold Entry.cost
    exact Nat.pow_le_pow_right (by have := hr.large'; omega) (by omega)
  refine bundle_of h ⟨?_,?_⟩ hr.parcel.count
  · intro i
    have hs := hr.single i
    exact ⟨hs.depth,hs.card.trans he,hs.within.trans h,hl i⟩
  exact fun i t hne => hr.parcel.remote hr.interior hr.base hr.positive i t hne.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still
end
