module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample.Price.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample.Leg

/-! Uniform finite-template prediction bounds in the actual axial unit. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample

open Critical Filter MeasureTheory NonGaussian Stress.Fixed
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {R a₁ b₁ : ℝ}

/-- The prediction cost is controlled by the fixed synthesis coefficients
uniformly over the sequences that realize the same field and radius. -/
theorem price {κ : Type} [Fintype κ]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hR : 0 < R) (hb : b₁ < R)
    (c : κ → Label a₁ b₁ →₀ ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {a : ℕ → Spacing} {r : ℕ → ℕ}, Vanishing a →
      Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q) →
      Tendsto (fun n => (a n).val * (r n : ℝ)) atTop (𝓝 R) →
      ∀ᶠ n in atTop, ∑ i, prediction (inner hν (a n) (r n) (c i)).val (r n) ≤ A :=
  price_of_leg hν hR hb c fun _ hθ => leg hν hS hp hQ hθ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample
