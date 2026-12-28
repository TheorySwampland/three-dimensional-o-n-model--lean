module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond.Endpoint

/-! The full crossing table and all signs of the other colour may be
observed. For the chosen colour, only the signs of components touching
the rim are omitted. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete

open MeasureTheory StatisticalMechanics
open Stress.Fixed.Gap
open Bond (Sample)

structure Uncolored (A : Finset Site) (i : Fin 2) (E : Set Sample) : Prop where
  measurable : MeasurableSet E
  agree : ∀ ω ξ : Sample, Bond.restrict A ω = Bond.restrict A ξ →
    (∀ x ∈ A, ∀ j : Fin 2, j ≠ i → (ω.1 x).val j = (ξ.1 x).val j) →
    (∀ x ∈ A, |(ω.1 x).val i| = |(ξ.1 x).val i|) →
    (∀ x ∈ A, (¬ ∃ y ∈ Bond.rim A, Arm.connected (Bond.restrict A ω) i x y) →
      (ω.1 x).val i = (ξ.1 x).val i) → (ω ∈ E ↔ ξ ∈ E)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete
