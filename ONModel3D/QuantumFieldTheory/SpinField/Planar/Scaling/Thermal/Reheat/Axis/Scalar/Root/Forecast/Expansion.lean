module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Cell.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Sample.Definition

/-! Finite real combinations of bounded annular magnetic readouts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast

open Critical
open Infrared.Moving (Cell annulus)

abbrev Expansion := Cell annulus →₀ ℝ

def evaluate {S : LatticeFamily} (hS : IsRawField S) (a z : Spacing) :
    Expansion →ₗ[ℝ] Infrared.Observable :=
  Finsupp.linearCombination ℝ fun X : Cell annulus => Infrared.Moving.sample hS a z X.row

theorem evaluate_atom {S : LatticeFamily} (hS : IsRawField S) (a z : Spacing)
    (X : Cell annulus) (c : ℝ) :
    evaluate hS a z (Finsupp.single X c) = c • Infrared.Moving.sample hS a z X.row :=
  Finsupp.linearCombination_single _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast
end
