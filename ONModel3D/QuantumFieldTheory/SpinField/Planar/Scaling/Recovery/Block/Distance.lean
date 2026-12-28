module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Distance.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Distance.Estimate

/-! # Approximation of joint densities by regional magnetic records

The first estimate keeps the second physical observation intact.
When both sets have available records and predict the other set,
the second estimate uses the finite table of the two records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Distance

open Critical Scaling MeasureTheory Filter
open Cell (Row read mean information)
open Strong.Mesh (field)
local notation "Ω" => SpinConfiguration 2

open Block.Compact (Joint Approx)
open Variation (project table)
open NonGaussian (betaChi)
open QFTInfra.Foundation

variable {A B : ℕ → Set Site} {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {b c : ℕ → Cut}
    {K : ℕ → Ω × Ω → ℝ}

theorem estimate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hg : Gap A B)
    (hk : ∀ᶠ i in atTop, Joint ν.toMeasure (information (A i)) (information (B i)) (K i))
    (ha : One A B ν S z a b) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ i in atTop,
      (∫ q, |K i q - project ν.toMeasure (sample S z a b j i) (K i) q|
        ∂ν.toMeasure.prod ν.toMeasure) < ε :=
  ha.estimate hS hk (hg.approx hν hk)

theorem paired {D E : Set (Point 2)} {μ ξ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hg : Gap A B)
    (hk : ∀ᶠ i in atTop, Joint ν.toMeasure (information (A i)) (information (B i)) (K i))
    (ha : One A B ν S z a b) (hb : One B A ν S z a c)
    (hD : Generates D μ b) (hE : Generates E ξ c) (hA : Contains D a A) (hB : Contains E a B) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ i in atTop,
      (∫ q, |K i q - table ν.toMeasure (sample S z a b j i) (sample S z a c j i) q|
        ∂ν.toMeasure.prod ν.toMeasure) < ε :=
  ha.paired hb hS hk (local_record hS z hD hA) (local_record hS z hE hB)
    (hg.approx hν hk)
    (hg.symm.approx (K := fun i => K i ∘ Prod.swap) hν
      (hk.mono fun _ hi => Variation.swapped hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Distance
end
