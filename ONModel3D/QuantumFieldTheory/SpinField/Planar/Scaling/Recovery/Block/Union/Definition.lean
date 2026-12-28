module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Finite.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Local
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Compare all observed spins with a finite magnetic record in each
region. The length is fixed before the mesh is refined. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union

open Critical Filter MeasureTheory Scaling
local notation "Ω" => SpinConfiguration 2

def Error {I : Type} (ν : ProbabilityMeasure Ω) (S : LatticeFamily) (z : Spacing → Spacing)
    (a : ℕ → Spacing) (A : ℕ → I → Set Site) (b : I → ℕ → Cut) (Y : Field 2 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    let F := Strong.Mesh.field S z (a n)
    (∫ σ, ((ν.toMeasure[Y ∘ F | ⨆ i, Cell.information (A n i)]) σ -
      (ν.toMeasure[Y ∘ F |
        MeasurableSpace.comap (fun σ i => Cell.read (b i) j (F σ)) inferInstance]) σ)^2
        ∂ν.toMeasure) < ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union
