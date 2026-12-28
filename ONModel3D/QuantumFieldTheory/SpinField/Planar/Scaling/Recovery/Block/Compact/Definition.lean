module

public import Mathlib.MeasureTheory.Integral.Prod

/-! # A density on the product of two observation fields -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact

open MeasureTheory Filter

variable {Ω : Type} [m : MeasurableSpace Ω]

structure Joint (μ : Measure Ω) (mA mB : MeasurableSpace Ω) (K : Ω × Ω → ℝ) : Prop where
  measurable : Measurable[mA.prod mB] K
  integrable : letI := m; Integrable K (μ.prod μ)
  nonneg : ∀ q, 0 ≤ K q
  test : letI := m; ∀ F : Ω × Ω → ℝ, Measurable[mA.prod mB] F →
    (∀ q, F q ∈ Set.Icc (0:ℝ) 1) →
    (∫ σ, F (σ,σ) ∂μ) = ∫ q, K q * F q ∂μ.prod μ

/-- An alphabet at the second end, and a function of the first
sample for every symbol. The size of the alphabet can be prescribed
independently of the state and the regions. -/
def Approx (μ : Measure Ω) (mB : MeasurableSpace Ω) (K : Ω × Ω → ℝ)
    (n : ℕ) (ε : ℝ) : Prop :=
  letI := m
  ∃ f : Ω → Fin n, Measurable[mB] f ∧ ∃ g : Fin n → Ω → ℝ,
    (∀ k, Integrable (g k) μ) ∧ (∫ q, |K q - g (f q.2) q.1| ∂μ.prod μ) ≤ ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact
end
