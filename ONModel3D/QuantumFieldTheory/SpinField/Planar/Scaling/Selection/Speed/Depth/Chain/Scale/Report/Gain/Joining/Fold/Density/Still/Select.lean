module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Bundle

/-! Read exactly the listed exterior letters. Each retained ring uses the original input cells and the same block channel. -/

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

abbrev Selected (Y : Signal.Mark → ℕ × Finset Site) (w : List Signal.Mark) (A : Type)
    (E : Finset (Survey.Index w)) :=
  ∀ i : ↥E, ↥(Y (w.get i.val)).2 → A

def gate (h : Survey.sites K Y w ⊆ S) (i : Survey.Index w) :
    Kernel (↥S → A) (↥(Y (w.get i)).2 → A) :=
  Entry.sample K (Y (w.get i)) (fun _ ht =>
    h (Survey.included K Y w i (by
      simp only [Survey.support,mem_insert]
      exact .inr (.inr (.inr ht)))))

def selected (h : Survey.sites K Y w ⊆ S) (E : Finset (Survey.Index w)) :
    Kernel (↥S → A) (Selected Y w A E) :=
  Kernel.independent fun i : ↥E => gate h i.val

theorem selected_located (h : Survey.sites K Y w ⊆ S) (E : Finset (Survey.Index w))
    (hl : ∀ i ∈ E, (↑(inputs K (Y (w.get i)).2 (Y (w.get i)).1) : Set Site) ⊆ Uᶜ) :
    Located (selected h E) Uᶜ := by
  intro x y e
  funext o
  change (∏ i : ↥E, (gate h i.val).prob x (o i)) = ∏ i : ↥E, (gate h i.val).prob y (o i)
  refine prod_congr rfl fun i _ => ?_
  unfold gate Entry.sample
  refine congrArg (fun v => (Meet.Erase.rows K (Y (w.get i.val)).2
    (Y (w.get i.val)).1 v).mass (o i)) ?_
  exact funext fun z => e _ (hl i.val i.property z.property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still
end
