module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Distance.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation

/-! One regional record for each law in a moving sequence.
Remote observations may be arbitrary bounded measurable tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Distance

open Planar.Recovery
open Recovery.Block (Generates Contains Inside)
open Critical MeasureTheory Filter
open Cell (Row read mean information)
open Strong.Mesh (field)
local notation "Ω" => SpinConfiguration 2

def One (A B : ℕ → Set Site) (ν : ℕ → ProbabilityMeasure Ω) (S : LatticeFamily)
    (z : ℕ → Spacing) (a : ℕ → Spacing) (b : ℕ → Cut) : Prop :=
  ∀ d : ℝ, 0 < d → ∀ᶠ j : ℕ in atTop, ∀ᶠ i : ℕ in atTop,
    ∀ Y : Ω → ℝ, Measurable Y → (∀ σ, Y σ ∈ Set.Icc (0:ℝ) 1) → DependsOn Y (B i) →
      let F := field S (fun _ => z i) (a i)
      (∫ σ, (((ν i).toMeasure[Y | information (A i)]) σ -
        mean (ν i) b j F Y (read b j (F σ)))^2 ∂(ν i).toMeasure) < d

open QFTInfra.Foundation

variable {A B : ℕ → Set Site} {ν : ℕ → ProbabilityMeasure Ω} {S : LatticeFamily}
    {z : ℕ → Spacing} {a : ℕ → Spacing} {b c : ℕ → Cut}
    {K : ℕ → Ω × Ω → ℝ}

def sample (S : LatticeFamily) (z : ℕ → Spacing) (a : ℕ → Spacing)
    (b : ℕ → Cut) (j i : ℕ) (σ : Ω) := read b j (field S (fun _ => z i) (a i) σ)

theorem measurable (hS : IsRawField S) (z : ℕ → Spacing) (a : ℕ → Spacing)
    (b : ℕ → Cut) (j i : ℕ) : Measurable (sample S z a b j i) :=
  (Cell.measurable_read b j).comp (lattice_scaled hS (fun _ => z i) (a i)).1

theorem local_record {D : Set (Point 2)} {μ : FieldLaw 2}
    (hS : IsRawField S) (z : ℕ → Spacing) (hb : Generates D μ b)
    (hA : Contains D a A) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ i : ℕ in atTop,
      Measurable[information (A i)] (sample S z a b j i) := by
  filter_upwards with j
  filter_upwards [Block.Prediction.available hS z hb hA j] with i hi
  exact Cell.measurable_local (measurable hS z a b j i) (Cell.depends_read b j hi)

theorem One.predict (h : One A B ν S z a b) (hS : IsRawField S) :
    ∀ η > 0, ∀ᶠ j : ℕ in atTop, ∀ᶠ i : ℕ in atTop,
      Recovery.Block.Variation.Predict (ν i).toMeasure (information (A i)) (information (B i))
        (sample S z a b j i) η := by
  intro η he
  filter_upwards [h (η^2) (pow_pos he _)] with j hj
  filter_upwards [hj] with i hi
  exact Recovery.Block.Variation.physical (F := field S (fun _ => z i) (a i)) (lattice_scaled hS (fun _ => z i) (a i)).1 he hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Distance
end
