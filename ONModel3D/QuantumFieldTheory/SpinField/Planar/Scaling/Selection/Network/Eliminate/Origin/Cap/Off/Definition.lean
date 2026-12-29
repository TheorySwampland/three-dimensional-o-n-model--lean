module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Polynomial

/-! A signed pairing bound for compact exterior windows missing a coordinate plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Off

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Multiple.Expansion.Window (Table)
open Recovery.Strong.Mesh (field)
open Equator.Rigid (normalizedLaw axialUnit)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

def Away (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily)
    (a : ℕ → Spacing) (X : ℕ → Observable) (Q : FieldLaw 2) (R B : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (A : Table ι), A.compact →
    (∀ j k x, x ∈ tsupport ⇑((A.term j).f k) → R < radius x ∧ x 0 ≠ 0) →
    ∀ ε > (0 : ℝ), ∀ᶠ i in atTop,
      |∫ σ, X i σ * A.value (field S (axialUnit hν) (a i) σ) ∂ν.toMeasure| ≤
        B * Cube.l2 (normalizedLaw Q).toMeasure A.value + ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Off
end
