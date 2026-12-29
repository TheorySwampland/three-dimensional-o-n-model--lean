module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion

/-! Translate a series by one multi-index, inserting zeros outside
the translate of the nonnegative cone. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {n j k N : ℕ}

open Recovery.Layer.Band.Tree (combine)
open Restart.Layer (potential potential_zero)

variable {ι : Type*} {h : Row ι hk}

variable [DecidableEq ι]

noncomputable def jump (a : ι →₀ ℕ) (x : Row ι hk) (d : ι →₀ ℕ) :=
  if a ≤ d then x (d - a) else 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
end
