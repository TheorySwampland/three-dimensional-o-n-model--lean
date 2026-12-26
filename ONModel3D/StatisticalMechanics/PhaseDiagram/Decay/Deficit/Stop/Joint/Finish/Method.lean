module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Method

/-! The current test on the active face uses the whole protected prefix, onset/last.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Finish

open MeasureTheory Finset Report Ladder
open QuantumFieldTheory.SpinField.Critical (RealTest)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {φ : RealTest} {β A κ b b₁ b₂ c c₁ τ s C δ d D γ C₁ : ℝ} {n p R K m : ℕ}
  {P : Protocol ↥(slab s (thickness n) R) K} {I : Type}
  {𝒯 : Test i j ν R (firstOrder κ n) (lastOrder A R) A P I}

/-- Only histories protected by both tests up to and including the current time
need to supply the low cumulants. -/
def Interior (𝒯 : Test i j ν R (firstOrder κ n) (lastOrder A R) A P I)
    (hq : Signal (signal i j (slab s (thickness n) R))) (m p : ℕ) (b c δ D C τ : ℝ) : Prop :=
  let q := signal i j (slab s (thickness n) R)
  let Q := scaled i j ν R (slab s (thickness n) R)
  let μ := ν.toMeasure
  let L := firstOrder κ n
  let J := lastOrder A R
  let H := fun x : ↥(slab s (thickness n) R) => (x.val 0).toNat
  let v := pairRadius κ n
  let hreg := hq.regular μ
  ∀ g, ∀ h : Keeping P q 𝒯.pass g, (P.total q μ fun ξ σ => 1 - g K ξ σ) ≤ tiny κ b n →
    Warm (h.walk hreg) Q P.site H m J L R A v δ
      (startGain L (thickness n) c v) (Mark.label s (thickness n)) →
    ∃ inner : ℕ → Record K → Prop, (∀ k, Known k (inner k)) ∧
      (∀ k < K, ∀ ξ, (∀ j ≤ k, Exterior P q μ (g K) (reserve κ b n) j ξ ∧ inner j ξ) →
        Current P k (center P q μ (g K) k ξ) Q (δ/2)) ∧
      let act := allow P q μ (g K) (reserve κ b n) inner (Fence 𝒯 h hreg D v)
      ∀ u : Guard P q μ (g K) (reserve κ b n) act,
        Closed (u.system h hreg).chance.tree (u.system h hreg).time inner (fee n) ∧
        StableColumn (u.system h hreg) act Q P.site H m J L R A (radius κ n) (C * τ + error n p)

/-- Uniform estimates for the same screened family as the cap and suborder tests. -/
def Uniform (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ c > (0:ℝ), ∃ δ > (0:ℝ), δ ≤ c ∧ δ ≤ 1/16 ∧ ∃ A₀ : ℝ, ∀ A ≥ A₀,
    ∃ κ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ b > (0:ℝ), ∀ γ > (0:ℝ),
    ∃ η₁ > 0, ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ c₁ C₁ d D : ℝ, 0 < c₁ → ∀ p : ℕ,
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ C : ℝ, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → Late i j ν η C₀ fun R =>
      ∃ m₀ : ℕ, ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ (K m : ℕ)
        (P : Protocol ↥(slab s (thickness n) R) K)
        (step : ↥(slab s (thickness n) R) × Fin m ≃ Fin K), m₀ ≤ m →
        Faces P (signal i j _) ν.toMeasure step R (unit i j ν R) τ γ c₁ C₁ →
        ∀ (I : Type) [Fintype I] (𝒯 : Test i j ν R (firstOrder κ n) (lastOrder A R) A P I)
          (e : ℝ), (Cover 𝒯 d e ∧ ∃ d' : ℝ, Cap.Static 𝒯 d' ((n:ℝ)^(-4:ℝ))) →
           ∀ hq, Interior 𝒯 hq m p b c δ D C τ

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Finish
end
