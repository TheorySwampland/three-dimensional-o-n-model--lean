module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Assembly.Phase

/-! The interior estimate with all currents, stopping prices and the error of the two columns. -/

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
  {𝒯 : Test i j ν R (firstOrder κ n) (lastOrder A R) A P I}
  {g : ℕ → Record K → SpinConfiguration N → ℝ}
  {F : Factor A C p} {E : Setup 𝒯 g m (pairRadius κ n)}
  {f : ℕ → Record K → Prop}

local notation "r₀" => atScale κ b δ n h
local notation "g₁" => One.rate P (unit i j ν R)

variable {step : ↥(slab s (thickness n) R) × Fin m ≃ Fin K} {γ c₁ C₁ e : ℝ}
  (V : Ready F κ b c δ d D a Z n h (lastOrder A R) R m (unit i j ν R))

include V

theorem Ready.interior (hN : 2 ≤ N.val) (hij : i ≠ j)
    (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hF : Faces P (signal i j _) ν.toMeasure step R (unit i j ν R) τ γ c₁ C₁)
    (hC : Cover 𝒯 d e) (hs : ∃ d', Cap.Static 𝒯 d' ((n:ℝ)^(-4:ℝ)))
    (hq : Signal (signal i j (slab s (thickness n) R)))
    (hL : Phase i j ν F κ b δ τ n h R m P)
    {p₀ : ℕ} (he : (r₀).ω ≤ Joint.error n p₀) :
    Joint.Finish.Interior 𝒯 hq m p₀ b c δ D 1 τ := by
  dsimp only [Joint.Finish.Interior]
  intro g hk hg hw
  let E := V.setup hN hij hk (hq.regular ν.toMeasure)
  obtain ⟨H,hd,ho⟩ := V.run E hτ hτ' hF hC hw
  obtain ⟨f,hf,hm,h₀⟩ := hL H hg
  have hp := H.protect (z := reserve κ b n) V.allowance V.room V.face hm
  refine ⟨H.gate a f,H.gate_known a hf,hp,?_⟩
  intro G
  have h₁ := h₀ G (fun _ _ ht => ht.2.2.1.2.2)
  have h₂ : Prepared n κ A p δ H.exponent D 1 (1/10^10) Z c a C := by
    rw [hd]
    exact V.matrix
  obtain ⟨hx,hy⟩ := H.complete G V.large V.power V.product V.improvement hp ho
    h₂ V.matrixMany hs h₁ (V.price H)
  exact ⟨hx,fun f hf hf' => (hy f hf hf').trans (by rw [one_mul]; exact add_le_add le_rfl he)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
