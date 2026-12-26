module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Assembly.Diagonal

/-! Closure on the actual kept law, with one exceptional probability for both normalized blocks. -/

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

namespace Run

variable (H : Run (atScale κ b δ n h) E F δ D τ)
  (G : Guard P (signal i j _) ν.toMeasure (g K) (reserve κ b n)
    (H.act a (reserve κ b n) f))
local notation "S₀" => G.system E.keep E.reg

theorem complete (hn : 240 ≤ n) (hκ : 0 < κ) (hδ : 4 ≤ δ*p) (hP : 20 ≤ p*κ/10^5)
    (h₁ : H.Protected a (reserve κ b n) f)
    (ho : H.opening = initialCost κ c n)
    (hp : Prepared n κ A p δ H.exponent D 1 (1/10^10) Z c a C)
    (hm : Many R J m (pairRadius κ n) 1 δ)
    (hs : ∃ d', Cap.Static 𝒯 d' ((n:ℝ)^(-4:ℝ)))
    (hl : H.Frozen S₀ (fee n) f) (hz : H.Paired Z) :
    Closed (S₀).chance.tree (S₀).time (H.gate a f) (fee n) ∧
      Joint.StableColumn S₀ (H.act a (reserve κ b n) f) E.board.Q P.site
        (fun x => (x.val 0).toNat) m J (firstOrder κ n) R A (radius κ n) (τ + (r₀).ω) := by
  have hn₁ : 1 ≤ n := by omega
  have he : shrink κ n < 1 := Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast (show 1 < n by omega)) (by linarith)
  have hE : 2 * reserve κ b n ≤ (r₀).E^2 :=
    (Real.sq_sqrt (mul_nonneg zero_le_two (Joint.reserve_pos κ b n).le)).ge
  have hc := H.cost (G.system E.keep E.reg) (Joint.Control.shrink_pos κ hn₁).le hδ
  exact H.close G hE (reserve_le κ b n) he (Joint.Control.fee_pos hn₁).le
    (hc.trans (fee_test hκ hn hP H.hp.le)) (H.diagonal G h₁ ho hp hm hs) hl hz

end Run

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
