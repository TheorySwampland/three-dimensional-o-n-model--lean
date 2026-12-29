module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition.Template

/-! A common annular magnetic reading for one oriented heat bond.
The sign agrees with the thermal derivative of the Gibbs density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i} {Q : FieldLaw 2}

def residual (ν : Bond.State) (hS : IsRawField S) (p : RealTest)
    (n : ℕ) (hn : 0 < n) (d : Fin 3) (F : Bond.Test) : Observable :=
  fun σ => (Unit.p ν n)⁻¹ * (readings ν (bondValue 2 (0,d)) - bondValue 2 (0,d) σ) -
    Bond.sample ν hS p (reciprocal n hn) F σ

def Prepared (ν : Bond.State) (hS : IsRawField S) (p : RealTest)
    (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (v : ℕ → ℕ) (hv : ∀ i, 0 < v i) : Prop :=
  ∀ a > (0:ℝ), ∀ ε > (0:ℝ), ∀ d : Fin 3, ∃ F : Bond.Test, Bond.Annular a F ∧
    (∀ᶠ i in atTop, prediction (residual ν hS p (u i) (hu i) d F) ⌊a * (u i:ℝ)⌋₊ ≤ ε) ∧
    (∀ᶠ i in atTop, prediction (residual ν hS p (v i) (hv i) d F) ⌊a * (v i:ℝ)⌋₊ ≤ ε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
