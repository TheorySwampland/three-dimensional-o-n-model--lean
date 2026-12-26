module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Assembly.Geometry
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Result

/-! The live tests on a screened protocol can precede both the matrix and scalar gates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance

open Filter MeasureTheory Finset Ladder Endpoint Report
open Joint (Mark Layout Warm Guard Fence Cover Closed fee reserve thickness radius pairRadius tiny)
open Joint.Control (Setup Prepared SettingAt fixed Many shrink initialCost)
open scoped Classical

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R J K m n h : ℕ} {A s τ C p δ D κ b c d a Z : ℝ} {I : Type} [Fintype I]
  {P : Protocol ↥(slab s (thickness n) R) K}
  {𝒯 : Test i j ν R (firstOrder κ n) J A P I}
  {g : ℕ → Record K → SpinConfiguration N → ℝ}
  {F : Factor A C p} {E : Setup 𝒯 g m (pairRadius κ n)}
  {f : ℕ → Record K → Prop}

local notation "r₀" => atScale κ b δ n h
local notation "g₁" => One.rate P (unit i j ν R)

/-- The predictable low tests and their conclusion at a later common stopping time. -/
def Phase (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (F : Factor A C p)
    (κ b δ τ : ℝ) (n h R m : ℕ) {s : ℝ} {K : ℕ}
    (P : Protocol ↥(slab s (thickness n) R) K) : Prop :=
  ∀ {I : Type} [Fintype I] {J : ℕ} {𝒯 : Test i j ν R (firstOrder κ n) J A P I}
    {g : ℕ → Record K → SpinConfiguration N → ℝ} {E : Setup 𝒯 g m (pairRadius κ n)}
    {D : ℝ} (H : Run (atScale κ b δ n h) E F δ D τ),
    P.total (signal i j _) ν.toMeasure (fun ξ σ => 1 - g K ξ σ) ≤ tiny κ b n →
    ∃ f : ℕ → Record K → Prop, (∀ k, Known k (f k)) ∧
      (∀ k < K, ∀ ξ, f k ξ → Joint.Live.Margin P m k
        (Joint.center P (signal i j _) ν.toMeasure (g K) k ξ) E.board.Q δ) ∧
      ∀ {act}, ∀ G : Guard P (signal i j _) ν.toMeasure (g K) (reserve κ b n) act,
        (∀ k ξ, act k ξ → f k ξ) → H.Frozen (G.system E.keep E.reg) (fee n) f

theorem phase {C' c' : ℝ} (H : Stage F κ b c δ d D a Z n h)
    (hL : Joint.Live.Ready δ κ p h C' n)
    (hN : 2 ≤ N.val) (hij : i ≠ j) (hy : 1 ≤ unit i j ν R) (hR : n ≤ R)
    (hZ : Zero.Pinched i j ν R C')
    (hi : Joint.Live.Initial i j ν R (thickness n) (tiny κ b n) c' (r₀).x)
    (hc : δ ≤ c') (hτ : 0 < τ) (hτ' : τ ≤ 1) (γ c₁ C₁ : ℝ) :
    ∃ m₀ : ℕ, ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ (K m : ℕ)
      (P : Protocol ↥(slab s (thickness n) R) K)
      (step : ↥(slab s (thickness n) R) × Fin m ≃ Fin K), m₀ ≤ m →
      Faces P (signal i j _) ν.toMeasure step R (unit i j ν R) τ γ c₁ C₁ →
      Phase i j ν F κ b δ τ n h R m P := by
  obtain ⟨m₀,h₀⟩ := hL.result hN hij (zero_le_one.trans H.high)
    ((by decide : 1 ≤ 10).trans H.first) (Joint.pair_pos κ hL.large)
    hy hR hZ hi hc hτ hτ' γ c₁ C₁
  refine ⟨m₀,?_⟩
  intro s hs hs' K m P step hm hf I _ J 𝒯 g E D U hg
  exact h₀ s hs hs' K m P step hm hf E.keep E.reg hg

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
