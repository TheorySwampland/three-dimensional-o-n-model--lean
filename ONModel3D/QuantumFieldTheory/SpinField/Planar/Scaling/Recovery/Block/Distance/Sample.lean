module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Distance.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Prediction

/-! # Letter predictions on the physical meshes

The field need only be measurable on each mesh. When a region is
eventually available, the finite record is also measurable with
respect to the corresponding physical spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Distance

open Critical Scaling MeasureTheory Filter
open Cell (Row read mean information)
open Strong.Mesh (field)
local notation "Ω" => SpinConfiguration 2

open QFTInfra.Foundation

variable {A B : ℕ → Set Site} {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {b c : ℕ → Cut}
    {K : ℕ → Ω × Ω → ℝ}

theorem Gap.symm (h : Gap A B) : Gap B A := by
  obtain ⟨M,n,hn⟩ := h
  refine ⟨M,n,hn.mono fun i hi => ⟨hi.1,hi.2.1.symm,?_⟩⟩
  intro x hx y hy
  rw [norm_sub_rev]
  exact hi.2.2 y hy x hx

def sample (S : LatticeFamily) (z : Spacing → Spacing) (a : ℕ → Spacing)
    (b : ℕ → Cut) (j i : ℕ) (σ : Ω) := read b j (field S z (a i) σ)

theorem measurable (hS : IsRawField S) (z : Spacing → Spacing) (a : ℕ → Spacing)
    (b : ℕ → Cut) (j i : ℕ) : Measurable (sample S z a b j i) :=
  (Cell.measurable_read b j).comp (lattice_scaled hS z (a i)).1

theorem local_record {D : Set (Point 2)} {μ : FieldLaw 2}
    (hS : IsRawField S) (z : Spacing → Spacing) (hb : Generates D μ b)
    (hA : Contains D a A) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ i : ℕ in atTop,
      Measurable[information (A i)] (sample S z a b j i) := by
  filter_upwards with j
  filter_upwards [Prediction.available hS z hb hA j] with i hi
  exact Cell.measurable_local (measurable hS z a b j i) (Cell.depends_read b j hi)

theorem One.predict (h : One A B ν S z a b) (hS : IsRawField S) :
    ∀ η > 0, ∀ᶠ j : ℕ in atTop, ∀ᶠ i : ℕ in atTop,
      Variation.Predict ν.toMeasure (information (A i)) (information (B i))
        (sample S z a b j i) η := by
  intro η he
  filter_upwards [h (η^2) (pow_pos he _)] with j hj
  filter_upwards [hj] with i hi
  exact Variation.physical (F := field S z (a i)) (lattice_scaled hS z (a i)).1 he hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Distance
end
