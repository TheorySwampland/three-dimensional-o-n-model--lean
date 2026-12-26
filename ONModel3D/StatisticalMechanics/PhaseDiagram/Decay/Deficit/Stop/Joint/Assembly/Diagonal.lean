module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Run.Close

/-! Using the current matrix estimates with the protected rows and the actual screened family. -/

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

include H in
theorem high : 4 + 402 / (δ/2) ≤ A := by
  have hd := H.layout.positive
  have h₁ : 10^11 ≤ A*δ := H.layout.reserve
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  linarith [H.layout.small]

theorem setting (h : H.Protected a (reserve κ b n) f) :
    SettingAt E (H.act a (reserve κ b n) f) g₁ δ H.exponent D 1 := by
  obtain ⟨γ,c₁,C₁,hF⟩ := H.ordered
  exact ⟨⟨δ/2,half_pos H.layout.positive,by linarith [H.layout.small],H.high,H.safe h⟩,
    ⟨H.depth,H.layout⟩,H.cover,⟨H.step,_,_,_,_,_,hF⟩,zero_le_one,
    fun k ξ => ⟨One.rate_nonneg _ _ _ _,H.rate k ξ⟩⟩

theorem diagonal (h : H.Protected a (reserve κ b n) f)
    (ho : H.opening = initialCost κ c n)
    (hp : Prepared n κ A p δ H.exponent D 1 (1/10^10) Z c a C)
    (hm : Many R J m (pairRadius κ n) 1 δ)
    (hs : ∃ d', Cap.Static 𝒯 d' ((n:ℝ)^(-4:ℝ))) :
    H.Diagonal S₀ a (reserve κ b n) Z (fee n) f := by
  have hw := H.warm
  rw [ho] at hw
  have hx : E.board.Start δ (initialCost κ c n) :=
    Joint.Control.Board.start_of_warm (P := E.board) rfl hw
  exact hp (E := E) G (H.setting h) (fun k _ hl => (hl k le_rfl).2.2.1.1)
    (One.scaled_le E.two E.ne H.scale) hm rfl hx hs

end Run

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
