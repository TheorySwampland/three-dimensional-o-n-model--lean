module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Comparison

/-! Two-copy Wick moments for a covariance whose entries are real
blocks. The majorant appearing in the trail still has scalar entries.
See continuity/real-wick.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor

open Finset Function Filter Large.Wick
open Stiffness.Predict (read reading avg dot)
open scoped ComplexConjugate Topology

variable {τ κ : Type*} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
  {S : Finset τ} {i j : τ} {u b : τ → κ → ℝ}
  {G : τ × κ → τ × κ → ℝ} {C : τ → τ → ℝ}

def pairing (S : Finset τ) (u b : τ → κ → ℝ) (G : τ × κ → τ × κ → ℝ)
    (σ : τ → κ → ℤˣ) : Finset (τ ⊕ τ) → ℝ :=
  double (fun a => read (reading S u σ) b a)
    fun a a' => ∑ k, ∑ l, reading S u σ a k * G (a,k) (a',l) * reading S u σ a' l

def moments (S : Finset τ) (u b : τ → κ → ℝ) (G : τ × κ → τ × κ → ℝ)
    (X : Finset (τ ⊕ τ)) : ℝ :=
  avg fun σ => pairing S u b G σ X

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor
end
