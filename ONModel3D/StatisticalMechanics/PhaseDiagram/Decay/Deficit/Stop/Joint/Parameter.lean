module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Interior

/-! Order of choices for the two-column estimate. The strength is selected only after the
constant multiplying it, and the lower bound on the number of phases may depend on the record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open MeasureTheory Finset Filter Report
open QuantumFieldTheory.SpinField.Critical (RealTest)

theorem gain_small {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {S : Finset Site}
    {q : ↥S → Ω → ℝ} {K R m : ℕ} {P : Protocol ↥S K} {step : ↥S × Fin m ≃ Fin K}
    {Y τ γ c C : ℝ} (hP : Faces P q μ step R Y τ γ c C) (hY : 0 < Y) (hτ : τ ≤ 1)
    (hm : ⌈16/Y⌉₊ ≤ m) (k : Fin K) (ξ : Record K) : P.gain k ξ ≤ 1/4 := by
  have hm₁ : (16:ℝ)/Y ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  have hm₂ : 16 ≤ Y*m := by rw [mul_comm]; exact (div_le_iff₀ hY).mp hm₁
  have h₁ := (hP.gain k ξ).trans ((div_le_iff₀ (show 0 < Y*m by linarith)).mpr
    (show τ ≤ (1/16) * (Y*m) by linarith))
  nlinarith

theorem budget_exponent {κ b₁ b₂ : ℝ} (hκ : 0 < κ) (h₁ : 0 < b₁) (h₂ : 0 < b₂) :
    ∃ b > (0:ℝ), κ*b < 1 ∧ b < b₁ ∧ b < b₂ := by
  let m := min (min b₁ b₂) (1/κ)
  have hm : 0 < m := lt_min (lt_min h₁ h₂) (by positivity)
  have h : m/2 < m := half_lt_self hm
  refine ⟨m/2,half_pos hm,?_,h.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
    h.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  rw [mul_comm,← lt_div_iff₀ hκ]
  exact h.trans_le (min_le_right _ _)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- Reduction at one protocol. Only the estimate on the stopped law and the two
model-specific terminal inputs remain. -/
theorem column_change (h : Setting β ν i j) (hstart : TerminalStart i j ν)
    (hscreen : Screened i j ν) (hu : Uniform i j ν) : ColumnChange i j ν := by
  have hN : 2 ≤ N.val := by have := h.lower; omega
  have ha : (0:ℝ) < 1/2 := by norm_num
  have ha' : (1:ℝ)/2 ≤ 1 := by norm_num
  obtain ⟨c,hc,hseed⟩ := seed h hstart
  obtain ⟨δ,hδ,hδc,hδ',A₀,h₀⟩ := hu c hc
  obtain ⟨A₁,h₁⟩ := hscreen (1/2) ha ha'
  obtain ⟨A₂,h₂⟩ := hseed (1/2) ha ha'
  let A := max (max A₀ A₁) (max A₂ (4+402/δ))
  have hA : 4 + 402/δ ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨κ₀,hκ₀,h₀⟩ := h₀ A ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨κ₁,hκ₁,h₁⟩ := h₁ A ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨κ₂,hκ₂,h₂⟩ := h₂ A ((le_max_left _ _).trans (le_max_right _ _))
  let κ := min (min κ₀ κ₁) (min κ₂ c)
  have hκ := lt_min (lt_min hκ₀ hκ₁) (lt_min hκ₂ hc)
  have hκc : κ ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨b₁,hb₁,h₁⟩ := h₁ κ hκ ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨b₂,hb₂,η₂,hη₂,h₂⟩ := h₂ κ hκ ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨b,hb,hb',hb₁',hb₂'⟩ := budget_exponent hκ hb₁ hb₂
  refine ⟨1/2,ha,ha',fun γ hγ => ?_⟩
  obtain ⟨η₀,hη₀,h₀⟩ := h₀ κ hκ ((min_le_left _ _).trans (min_le_left _ _)) b hb γ hγ
  obtain ⟨η₁,hη₁,h₁⟩ := h₁ b hb γ hγ
  refine ⟨min η₀ (min η₁ η₂),lt_min hη₀ (lt_min hη₁ hη₂),fun η hη hη' C₀ φ hφ _ s hs hs' c₁ C₁ hc₁ p => ?_⟩
  have hη₀' := hη'.trans (min_le_left _ _)
  have hη₁' := hη'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη₂' := hη'.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨d,D,n₁,h₁⟩ := h₁ η hη hη₁' C₀ c₁ C₁ hc₁ 1
  obtain ⟨n₂,h₂⟩ := h₂ b hb η hη hη₂' C₀
  obtain ⟨n₃,h₃⟩ := (room N A hκ hb hb' hb₁' hb₂' (by linarith : κ/1000 < c/2)
    hc₁ p).exists_forall_of_atTop
  obtain ⟨n₀,h₀⟩ := h₀ η hη hη₀' C₀ c₁ C₁ d D hc₁ p
  refine ⟨max (max n₀ n₁) (max n₂ n₃),fun n hn => ?_⟩
  obtain ⟨C,h₀⟩ := h₀ n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  obtain ⟨R₁,h₁⟩ := h₁ n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  obtain ⟨R₂,h₂⟩ := h₂ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hr := h₃ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hA' : 0 ≤ A := by linarith [show 0 < 402/δ by positivity]
  obtain ⟨R₃,h₃⟩ := ((last_large hA').eventually_ge_atTop (firstOrder κ n)).exists_forall_of_atTop
  refine ⟨16 * n^2 * C,fun τ hτ hτ' => ?_⟩
  obtain ⟨R₀,h₀⟩ := h₀ τ hτ hτ'
  refine ⟨max (max R₀ R₁) (max R₂ (max R₃ 1)),fun R hR hrec => ?_⟩
  obtain ⟨m₀,h₀⟩ := h₀ R ((le_max_left _ _).trans ((le_max_left _ _).trans hR)) hrec
  obtain ⟨m₁,h₁⟩ := h₁ R ((le_max_right _ _).trans ((le_max_left _ _).trans hR)) hrec
  have hseed' := h₂ R ((le_max_left _ _).trans ((le_max_right _ _).trans hR)) hrec s hs hs'
  have hR' := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hJ := h₃ R ((le_max_left _ _).trans hR')
  have hR₀ : 0 < R := (le_max_right _ _).trans hR'
  have hY : 0 < unit i j ν R := by
    have := Growth.double_pos h.state h.ne R
    rw [unit]
    positivity
  refine ⟨max (max m₀ m₁) ⌈16 / unit i j ν R⌉₊,fun K m P step hm hP => ?_⟩
  have hm' := (le_max_left _ _).trans hm
  obtain ⟨I,hi,𝒯,ht,hp⟩ := h₁ s τ hs hs' hτ hτ' K m P step ((le_max_right _ _).trans hm') hP
  rw [Nat.cast_one] at hp
  have hi' := h₀ s hs hs' K m P step ((le_max_left _ _).trans hm') hP I 𝒯 _ ht
    (signal_amp hN h.ne _)
  exact hi'.outcome h hφ hR₀ hκ hδ hδc hδ' hA hr hJ hseed' ht hp
    (gain_small hP hY hτ' ((le_max_right _ _).trans hm))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
