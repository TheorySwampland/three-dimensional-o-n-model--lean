module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Assembly.Initial

/-! All estimates on late records, with the observation strength fixed before the number of reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance

open Filter MeasureTheory Finset Ladder Endpoint Report
open Joint (Mark Layout Warm Guard Fence Cover Closed fee reserve thickness radius pairRadius tiny)
open Joint.Control (Setup Prepared SettingAt fixed Many shrink initialCost)
open scoped Classical

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R n p₀ : ℕ} {A τ C p δ D κ b c d a Z β η C₀ : ℝ}
  {F : Factor A C p}

/-- Uniformity in the width and in the screened family, at one record and one strength. -/
def Applied (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (R n p₀ : ℕ) (A κ b c δ d D τ γ c₁ C₁ : ℝ) : Prop :=
  ∃ m₀ : ℕ, ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ (K m : ℕ)
    (P : Protocol ↥(slab s (thickness n) R) K)
    (step : ↥(slab s (thickness n) R) × Fin m ≃ Fin K), m₀ ≤ m →
    Faces P (signal i j _) ν.toMeasure step R (unit i j ν R) τ γ c₁ C₁ →
    ∀ (I : Type) [Fintype I] (𝒯 : Test i j ν R (firstOrder κ n) (lastOrder A R) A P I)
      (e : ℝ), (Cover 𝒯 d e ∧ ∃ d' : ℝ, Cap.Static 𝒯 d' ((n:ℝ)^(-4:ℝ))) →
      ∀ hq, Joint.Finish.Interior 𝒯 hq m p₀ b c δ D 1 τ

theorem Stage.applied (H : Stage F κ b c δ d D a Z n (p₀+10))
    {U c' : ℝ} (hl : Joint.Live.Ready δ κ p (p₀+10) U n)
    (hN : 2 ≤ N.val) (hij : i ≠ j) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hY : 1 ≤ unit i j ν R) (hr : n ≤ R)
    (hZ : Zero.Pinched i j ν R U)
    (hi : Joint.Live.Initial i j ν R (thickness n) (tiny κ b n) c'
      (atScale κ b δ n (p₀+10)).x)
    (hc : δ ≤ c') (γ c₁ C₁ : ℝ)
    (hm : ∀ᶠ m : ℕ in atTop, Ready F κ b c δ d D a Z n (p₀+10)
      (lastOrder A R) R m (unit i j ν R)) :
    Applied i j ν R n p₀ A κ b c δ d D τ γ c₁ C₁ := by
  obtain ⟨m₁,h₁⟩ := phase H hl hN hij hY hr hZ hi hc hτ hτ' γ c₁ C₁
  obtain ⟨m₂,h₂⟩ := hm.exists_forall_of_atTop
  refine ⟨max m₁ m₂,?_⟩
  intro s hs hs' K m P step hm hF I _ 𝒯 e ht hq
  have h₃ : Phase i j ν F κ b δ τ n (p₀+10) R m P :=
    h₁ s hs hs' K m P step ((le_max_left _ _).trans hm) hF
  exact (h₂ m ((le_max_right _ _).trans hm)).interior hN hij hτ hτ' hF ht.1 ht.2 hq h₃
    (omega_le (by have := H.large; omega) p₀)

theorem Stage.late (H : Stage F κ b c δ d D a Z n (p₀+10))
    {U c' : ℝ} (hl : Joint.Live.Ready δ κ p (p₀+10) U n)
    (hs : Setting β ν i j) (hη : 0 < η) (hη' : η ≤ 1/10000)
    (hZ : Late i j ν η C₀ fun R => Zero.Pinched i j ν R U)
    (hi : Late i j ν η C₀ fun R => Joint.Live.Initial i j ν R (thickness n) (tiny κ b n) c'
      (atScale κ b δ n (p₀+10)).x)
    (hc : δ ≤ c') (hτ : 0 < τ) (hτ' : τ ≤ 1) (γ c₁ C₁ : ℝ) :
    Late i j ν η C₀ fun R => Applied i j ν R n p₀ A κ b c δ d D τ γ c₁ C₁ := by
  obtain ⟨R₀,h₀⟩ := Screen.late_unit hs hη (by linarith) C₀
  obtain ⟨R₁,h₁⟩ := hZ
  obtain ⟨R₂,h₂⟩ := hi
  obtain ⟨R₃,h₃⟩ := H.ready.exists_forall_of_atTop
  refine ⟨max n (max (max R₀ R₁) (max R₂ R₃)),?_⟩
  intro R hR hrec
  have hy : 1 ≤ unit i j ν R :=
    le_trans (by norm_num : (1:ℝ) ≤ 4) (h₀ R (by omega) hrec).2
  exact H.applied hl (by have := hs.lower; omega) hs.ne hτ hτ' hy (by omega)
    (h₁ R (by omega) hrec) (h₂ R (by omega) hrec) hc γ c₁ C₁ (h₃ R (by omega) _ hy)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
