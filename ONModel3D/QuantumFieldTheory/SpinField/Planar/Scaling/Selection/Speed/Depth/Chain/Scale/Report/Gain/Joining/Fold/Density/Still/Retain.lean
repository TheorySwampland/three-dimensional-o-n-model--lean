module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Integrate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Clipped

/-! Evaluate each retained leg from its own private output. Both whole-product tests therefore factor through the same restricted record. -/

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
variable [NormedAddCommGroup X]
    (mark : Fin 2 → A → ℝ)
    (G : (Survey.panel K Y mark w).Test → X → Direction)
    (x : X) (E : Finset (Survey.Index w))

local notation "T" => Survey.panel K Y mark w

open Profile (unitSeries base)

def retained (o : Selected Y w A E) : Direction :=
  ∏ i : ↥E,
    let D := fun y => (Survey.draw K Y w i.val y).mass (o i)
    let p := (T).pair i.val
    let a := Survey.marker K Y mark w i.val
    (unitSeries (G D) x * referenceRoot (unitSeries (G p) x))⁻¹ *
      (C (base (G D) * Real.sqrt (base (G p)))⁻¹ * G (fun y => D y * a y) x)

theorem retained_eq (o : Survey.Record Y w A) :
    retained mark G x E (pick E o) = values T G x E o := by
  exact (Finset.prod_subtype E (p := fun i => i ∈ E) (by simp)
    (fun i => (T).leg G o i x)).symm

theorem values_selected (h : Survey.sites K Y w ⊆ S) :
    report (channel h) (values T G x E) = report (selected h E) (retained mark G x E) := by
  rw [← selected_report]
  exact congrArg (report (channel h)) (funext fun o => (retained_eq mark G x E o).symm)

theorem clipped_selected (h : Survey.sites K Y w ⊆ S) (B ε : ℝ) (k j : ℕ) :
    report (channel h) (clipped T G x E B ε k j) =
      report (selected h E) (fun o => Crop.cut B ε k j E.card (retained mark G x E o)) := by
  rw [← selected_report]
  refine congrArg (report (channel h)) (funext fun o => ?_)
  exact congrArg (Crop.cut B ε k j E.card) (retained_eq mark G x E o).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still
end
