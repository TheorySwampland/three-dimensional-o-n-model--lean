module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Approximation.Limit

/-! The same constant works for bounded Borel observables at both ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Filter NonGaussian WallGate
open scoped Topology

open Approximation

theorem finiteEstimate_of_continuous {C : ℝ} (h : ContinuousEstimate C) : FiniteEstimate C := by
  intro p n k hp Ω hΩ F G hF hG hs ht
  let μ : ProbabilityMeasure (SpinConfiguration 2) := volumeLaw betaChi Ω 0 (exterior 0)
  let ν : ProbabilityMeasure (SpinConfiguration 2) := volumeLaw betaChi (box (8*p)) 0 (exterior 0)
  let ρ : ProbabilityMeasure (SpinConfiguration 2) :=
    volumeLaw betaChi (Ω \ box (32*s p n)) 0 (exterior 0)
  choose R f hc hf hb hμ hν using fun i => WallGate.approx μ ν (hF i) (hs i)
  choose D g hd hg ha hμ' hρ using fun j => WallGate.approx μ ρ (hG j) (ht j)
  have h₁ := (tendsto_det
    (A := fun r => Matrix.of fun i j => ∫ σ, f i r σ * g j r σ ∂μ.toMeasure)
    (B := Matrix.of fun i j => ∫ σ, F i σ * G j σ ∂μ.toMeasure)
    (fun i j => pair_limit μ (hc i) (hd j) (hb i) (ha j) (hμ i) (hμ' j))).abs
  have h₂ := tendsto_finsetProd Finset.univ fun i _ => abs_limit ν (hc i) (hb i) (hν i)
  have h₃ := tendsto_finsetProd Finset.univ fun j _ => abs_limit ρ (hd j) (ha j) (hρ j)
  refine le_of_tendsto_of_tendsto h₁
    (((h₂.const_mul (C^k)).mul h₃).mul_const ((C^k / Real.sqrt k.factorial)^n))
    (Eventually.of_forall fun r => ?_)
  exact h p n k hp Ω hΩ (fun i => f i r) (fun j => g j r)
    (fun i => hc i r) (fun j => hd j r) (fun i => hf i r) (fun j => hg j r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall
end
