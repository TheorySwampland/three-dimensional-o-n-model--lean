module

public import ONModel3D.Definition

/-! # Insertion estimates for a bounded family of pin densities -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The centered observation with the mesh normalization included in `p`. -/
def read (H : Site → Ω → ℝ) (V : Finset Site) (p : Site → ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ V, p i * (H i ω - 1)

/-- The one-site estimates and the even part of the two-angle estimate.
All joint moment inequalities are given after clearing denominators. -/
structure Bounds (ν : Measure Ω) (H Hπ : Site → Ω → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  measurable : ∀ i, Measurable (H i)
  measurable_pi : ∀ i, Measurable (Hπ i)
  bound : ∀ i ω, 0 ≤ H i ω ∧ H i ω ≤ C
  bound_pi : ∀ i ω, 0 ≤ Hπ i ω ∧ Hπ i ω ≤ C
  mean : ∀ i, (∫ ω, H i ω ∂ν) = 1
  insert_le : ∀ (i : Site) (J : Finset Site), i ∉ J →
    (∫ ω, H i ω * ∏ j ∈ J, H j ω ∂ν) ≤
      (1 + C * ∑ j ∈ J, (1 + ‖i-j‖)⁻¹) * ∫ ω, ∏ j ∈ J, H j ω ∂ν
  even_le : ∀ i j,
    (∫ ω, (H i ω + Hπ i ω - 2) * (H j ω + Hπ j ω - 2) ∂ν) ≤
      C / (1 + ‖i-j‖)^2

/-- The geometry fixes a single price `D` for every pair of subcollections.
It will also work for all positive Laplace parameters in the limit. -/
structure Separated (ν : Measure Ω) (H : Site → Ω → ℝ)
    (V W : Finset Site) (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  joint_le : ∀ I ⊆ V, ∀ J ⊆ W,
    (∫ ω, (∏ i ∈ I, H i ω) * ∏ j ∈ J, H j ω ∂ν) ≤
      D * (∫ ω, ∏ i ∈ I, H i ω ∂ν) * (∫ ω, ∏ j ∈ J, H j ω ∂ν)

/-- Global half-turn invariance, used only when controlling negative tails. -/
def HalfTurn (ν : Measure Ω) (H Hπ : Site → Ω → ℝ) : Prop :=
  ∀ (V : Finset Site) (p : Site → ℝ), ν.map (read Hπ V p) = ν.map (read H V p)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
