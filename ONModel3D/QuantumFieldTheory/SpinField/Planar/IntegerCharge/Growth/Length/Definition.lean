module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Stage.Limit

/-! Count exceptional dyadic indices in prefixes through the endpoint,
including both zero and the endpoint. The choice of a subsequence of
prefixes may depend on a fixed record exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length

open History Filter NonGaussian
open NonGaussian.Budget NonGaussian.Long.Profile
open scoped Topology

def Rare (a : ℕ → ℕ) (E : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, (count E 0 (a n + 1) : ℝ) ≤ ε * a n

structure Prefix (ν : State) (a : ℕ → ℕ) : Prop where
  grows : Tendsto a atTop atTop
  record : ∀ n, IsRecord (mass ν) (5/6) (a n)
  upper : ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ n in atTop, mass ν (a n) ≤ (2-θ) * a n
  slow : ∀ ρ τ : ℝ, 0 ≤ ρ → ρ < 3 → 0 < τ →
    Rare a {j | ¬ Slow (saved ν ρ) τ j}

def Poor (ν : State) (a : ℕ → ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/8 → ∀ j k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε →
    Rare a {v | Selected ν η v ∧ ε ≤ deficitAt ν k (v+j)}

def Skips (ν : State) (η : ℝ) (a : ℕ → ℕ) (P : ℕ → Prop) :=
  Rare a {v | Selected ν η v ∧ ¬ P v}

def Cone (ν : State) (η K : ℝ) (P : ℕ → Prop) : Prop :=
  ∀ D L : ℕ, K+2 ≤ D → 2*D ≤ L → ∀ k₀ : ℕ, 0 < k₀ →
    ∀ τ : ℝ, 0 < τ → τ < 1 → ∀ ξ : ℝ, 0 < ξ → ξ < τ/10 →
    ∃ V c : ℝ, 0 < V ∧ 0 < c ∧ c ≤ 1 ∧
      ∀ (δ : ℝ) (J : ℕ), 0 < δ → δ + 1/(k₀:ℝ)^2 ≤ 1/1000000 →
        ∃ A : ℝ, 0 < A ∧ ∀ᶠ k : ℕ in atTop,
          Long.Stage.ConeBoundOn ν K D L k₀ η τ δ J k V c A ξ P

def Retention (ν : State) (a : ℕ → ℕ) (K : ℝ) : Prop :=
  ∀ (D L : ℕ), K+2 ≤ D → 2*D ≤ L →
    ∀ᶠ k₀ : ℕ in atTop, ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∃ (δ : ℝ) (J : ℕ) (P : ℕ → Prop) (b : ℕ → ℕ), StrictMono b ∧
        Skips ν η (a ∘ b) P ∧ 0 ≤ δ ∧ δ + 1/(k₀:ℝ)^2 ≤ 1/1000000 ∧
        ∀ᶠ k : ℕ in atTop, ∃ I V : ℕ, Long.BoundOn ν K D L k₀ η τ δ J k I V P

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length
end
