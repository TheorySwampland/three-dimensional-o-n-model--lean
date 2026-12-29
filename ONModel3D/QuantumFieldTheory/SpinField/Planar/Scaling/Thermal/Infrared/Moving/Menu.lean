module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Board.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Step
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Unit

/-! The same finite set of annular readings predicts both ways at a fixed dyadic depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Critical Critical.Interaction MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics StatisticalMechanics.PhaseDiagram

def Menu (S : LatticeFamily) (b : ℕ → Length.Band) (a z : ℕ → Spacing) (Δ : ℝ) : Prop :=
  ∀ j : ℕ,
    let a' := scaledMesh (beat j) ∘ a
    let z' := scaledUnit Δ (beat j) ∘ z
    ∀ R : ℕ → ℕ, ∀ d : ℝ, 0 < d →
      ∃ N : ℕ, ∃ X : Fin N → Cell annulus, ∀ᶠ i in atTop,
        let W := fun k σ => (X k).row.apply (Real.sqrt 2 • ((z' i).val • S (a' i) σ))
        Panel.Predicts (XY.freeState (b i)) W (Panel.inner a' i) (Panel.outer a' R i) d ∧
        Panel.Predicts (XY.freeState (b i)) W (Panel.outer a' R i) (Panel.inner a' i) d

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {Y : FieldLaw 2} {Δ η c C : ℝ}

theorem menu (hS : IsRawField S) (h : Reheat.Realization S b a z Y)
    (hs : Scales Y Δ) (hg : Reheat.Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hw : ∀ j : ℕ, let a' := scaledMesh (beat j) ∘ a
      ∀ R : ℕ → ℕ, Panel.Measured (fun i => XY.freeState (b i)) a'
        (Panel.inner a') (Panel.outer a' R)) : Menu S b a z Δ := by
  intro j a' z' R d hd
  exact forecast hS (scale h hS hs (beat j)) hg hη hc hC (hw j R) hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
