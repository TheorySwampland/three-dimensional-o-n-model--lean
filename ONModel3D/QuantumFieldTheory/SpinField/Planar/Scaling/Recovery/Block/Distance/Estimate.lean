module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Distance.Sample

/-! # Density approximation from physical predictions

The two records may use distinct threshold lists and observe different
parts of the same field. The approximation alphabet may depend on the
accuracy, and is uniform along the sequence of meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Distance

open Critical Scaling MeasureTheory Filter
open Cell (Row read mean information)
open Strong.Mesh (field)
local notation "Ω" => SpinConfiguration 2

open Compact (Joint Approx)
open Variation (project table)
open NonGaussian (betaChi)
open QFTInfra.Foundation

variable {A B : ℕ → Set Site} {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {b c : ℕ → Cut}
    {K : ℕ → Ω × Ω → ℝ}

theorem One.estimate (h : One A B ν S z a b) (hS : IsRawField S)
    (hk : ∀ᶠ i in atTop, Joint ν.toMeasure (information (A i)) (information (B i)) (K i))
    (hap : ∀ δ > 0, ∃ n, ∀ᶠ i in atTop, Approx ν.toMeasure (information (B i)) (K i) n δ) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ i in atTop,
      (∫ q, |K i q - project ν.toMeasure (sample S z a b j i) (K i) q|
        ∂ν.toMeasure.prod ν.toMeasure) < ε := by
  refine Variation.estimate (A := information ∘ A) (B := information ∘ B)
    (u := sample S z a b) (.of_forall fun i => Cell.information_le (A i))
    (.of_forall fun i => Cell.information_le (B i)) hk ?_ (h.predict hS) hap
  exact .of_forall fun j => .of_forall fun i => measurable hS z a b j i

theorem One.paired (h : One A B ν S z a b) (h' : One B A ν S z a c)
    (hS : IsRawField S)
    (hk : ∀ᶠ i in atTop, Joint ν.toMeasure (information (A i)) (information (B i)) (K i))
    (hu : ∀ᶠ j in atTop, ∀ᶠ i in atTop,
      Measurable[information (A i)] (sample S z a b j i))
    (hv : ∀ᶠ j in atTop, ∀ᶠ i in atTop,
      Measurable[information (B i)] (sample S z a c j i))
    (hap : ∀ δ > 0, ∃ n, ∀ᶠ i in atTop, Approx ν.toMeasure (information (B i)) (K i) n δ)
    (haq : ∀ δ > 0, ∃ n, ∀ᶠ i in atTop,
      Approx ν.toMeasure (information (A i)) (K i ∘ Prod.swap) n δ) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ i in atTop,
      (∫ q, |K i q - table ν.toMeasure (sample S z a b j i) (sample S z a c j i) q|
        ∂ν.toMeasure.prod ν.toMeasure) < ε :=
  Variation.paired (A := information ∘ A) (B := information ∘ B)
    (u := sample S z a b) (v := sample S z a c)
    (.of_forall fun i => Cell.information_le (A i))
    (.of_forall fun i => Cell.information_le (B i)) hk hu hv
    (h.predict hS) (h'.predict hS) hap haq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Distance
end
