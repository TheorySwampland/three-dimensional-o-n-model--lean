module

public import ONModel3D.Definition.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Definition
public import Mathlib.Probability.Distributions.Gaussian.Basic

/-!
# Long-distance fluctuations of an ordered phase

Use the fixed magnetization of one state to center the lattice field.
The massless Green function uses Euclidean distance in physical space.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open scoped BigOperators InnerProductSpace Topology

variable {N : ℕ+}

/-- All positive real length scales, ordered by their numerical value. -/
abbrev Scale : Type := ↥(Set.Ioi (0 : ℝ))

/-- The centered lattice fluctuation, tested at sites x/R with the three-dimensional
massless normalization. One measurable random distribution serves every test. -/
def IsFluctuation (v : SpinSpace N) (R : Scale) (F : SpinConfiguration N → Field N) : Prop :=
  Measurable F ∧ ∀ (σ : SpinConfiguration N) (f : SpinTest N),
    HasSum (fun x : Site =>
      R.val ^ (-(5 : ℝ) / 2) * ⟪f (fun i => (x i : ℝ) / R.val), (σ x).val - v⟫_ℝ)
      (F σ f)

/-- Pair vector tests through the orthogonal projection onto the tangent plane
at the unit vector e and the massless Green function on Euclidean three-space.
The value on the diagonal is immaterial for this Lebesgue integral. -/
def transverseKernel (e : Spin N) (f g : SpinTest N) (p : Point 2 × Point 2) : ℝ :=
  (⟪f p.1, g p.2⟫_ℝ - ⟪f p.1, e.val⟫_ℝ * ⟪e.val, g p.2⟫_ℝ) /
    (4 * Real.pi * Real.sqrt (∑ i, (p.1 i - p.2 i) ^ 2))

/-- Every vector test has a centered Gaussian law. As tests are closed under
linear combinations this fixes the joint Gaussian field, including zero modes. -/
def IsTransverseFreeField (e : Spin N) (α : ℝ) (μ : FieldLaw N) : Prop :=
  (∀ f : SpinTest N, IsGaussian (μ.toMeasure.map (fun ω => ω f)) ∧
    (∫ ω, ω f ∂μ.toMeasure) = 0) ∧
  ∀ f g : SpinTest N, Integrable (transverseKernel e f g) ∧
    (∫ ω, ω f * ω g ∂μ.toMeasure) = α * ∫ p, transverseKernel e f g p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
