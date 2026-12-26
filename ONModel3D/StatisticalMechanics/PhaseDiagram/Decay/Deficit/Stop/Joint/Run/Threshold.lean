module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Run.Gate

/-! The matrix and low tests at one stopped time and their dependence on the scalar thresholds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance

open MeasureTheory Finset Ladder Endpoint Report
open Joint (Mark Layout Warm Guard Fence Cover)
open Joint.Control (Setup)
open scoped Classical

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R L J K m : ℕ} {A s w τ C p δ D : ℝ} {I : Type} [Fintype I]
  {P : Protocol ↥(slab s w R) K} {𝒯 : Test i j ν R L J A P I}
  {g : ℕ → Record K → SpinConfiguration N → ℝ}
  {r : Rate} {F : Factor A C p} {E : Setup 𝒯 g m (r.y/4)}

open Joint (Threshold Closed)
open Joint.Control (fixed)

namespace Run

variable (H : Run r E F δ D τ) {S : Low.Stop E.board.T}
  {f : ℕ → Record K → Prop} {a Z q z : ℝ}

local notation "g₁" => One.rate P (unit i j ν R)
local notation "v₁" => P.keepDrift (signal i j _) (g K)

/-- The matrix thresholds first supply the simultaneous majorants. They improve when the
noise and then the drift of the pair have been estimated. -/
def Diagonal (H : Run r E F δ D τ) (S : Low.Stop E.board.T)
    (a z Z q : ℝ) (f : ℕ → Record K → Prop) : Prop :=
  ∃ W : Threshold (Joint.Control.Price.Index R) K, W.cost r.ε ≤ q/4 ∧
    (∀ ξ, ¬ E.board.inside (fixed 𝒯) a δ (S.time ξ) ξ → ∃ α, W.level α ≤ W.X α ξ) ∧
    ∀ b ≥ (1:ℝ), W.Bounded S.chance.tree b →
      Joint.Majorants S E.board.Q P.site m J E.board.Λ p δ b C ∧
      (Joint.LowerBound S E.board.Q P.site m J E.board.Λ g₁ p δ b r.y →
        Joint.HeatBound S E.board.Q P.site m J E.board.Λ p δ b C ∧
        (Joint.DriftBound S E.board.Q P.site m J E.board.Λ (H.act a z f) p δ b r.y (1/10^10) Z →
          W.Better S.chance.tree b r.ε))

/-- The low rows close after paying the fourth cumulant and drift responses. -/
def Frozen (H : Run r E F δ D τ) (S : Low.Stop E.board.T) (q : ℝ)
    (f : ℕ → Record K → Prop) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (W : Threshold ι K), W.cost r.ε ≤ q/4 ∧
    (∀ ξ, ¬ f (S.time ξ) ξ → ∃ α, W.level α ≤ W.X α ξ) ∧
    ∀ b ≥ (1:ℝ), W.Bounded S.chance.tree b →
      Joint.Replies S E.board.Q P.site m g₁ v₁ p δ b (r.third τ) r.x →
      W.Better S.chance.tree b r.ε ∧ H.LowPrice S b

variable (G : Guard P (signal i j _) ν.toMeasure (g K) z (H.act a z f))
local notation "S₀" => G.system E.keep E.reg

theorem prior (hE : 2*z ≤ r.E^2) (hz : z ≤ 1) {b : ℝ} (hb : 1 ≤ b)
    (hs : (H.tests S₀).Bounded (S₀).chance.tree b)
    (hm : Joint.Majorants S₀ E.board.Q P.site m J E.board.Λ p δ b C) :
    H.Prior S₀ b := by
  have hl (ξ : Record K) (k : ℕ) (hk : k < (S₀).time ξ) :=
    (G.step E.keep E.reg).mp hk k le_rfl
  exact ⟨hb,⟨rfl,H.hp,H.fit.base,fun ξ k hk => (hl ξ k hk).2.2.1.2.1,hs⟩,hm,
    fun ξ => (G.energy E.keep E.reg ξ).trans hE,
    fun ξ => (G.shift E.keep E.reg ξ).trans (by linarith),
    fun ξ k hk => (hl ξ k hk).2.2.2⟩

end Run

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
