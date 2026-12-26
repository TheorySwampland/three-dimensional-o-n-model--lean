module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Method
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Parameter

/-! Using the extra static estimate of the screened family at the common stop. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Finset Filter Report


variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- Use the very same tests in the static and the dynamic estimates. -/
theorem screened (hN : 2 ≤ N.val) (hij : i ≠ j) (h : Cap.Input i j ν) : Screened i j ν := by
  intro a ha ha'
  obtain ⟨A₀,hA₀⟩ := h a ha ha'
  refine ⟨A₀,fun A hA => ?_⟩
  obtain ⟨κ₀,hκ₀,hk⟩ := hA₀ A hA
  refine ⟨κ₀,hκ₀,fun κ hκ hκ' => ?_⟩
  obtain ⟨b,hb,hb'⟩ := hk κ hκ hκ'
  refine ⟨b,hb,fun β _ γ hγ => ?_⟩
  obtain ⟨η₁,hη₁,hη'⟩ := hb' γ hγ
  refine ⟨η₁,hη₁,fun η hη hη'' C₀ c C hc => ?_⟩
  obtain ⟨d,d',n₀,hn₀⟩ := hη' η hη hη'' C₀ c C hc 4
  obtain ⟨n₁,hn₁⟩ := (Cap.pieces_eventually (ν := ν) hN hij hκ d d' 1).exists_forall_of_atTop
  refine ⟨d,0,max (max n₀ n₁) 1,fun n hn' => ?_⟩
  have hn := (le_max_left _ _).trans hn'
  have hn₀' : (1:ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn'
  obtain ⟨R₀,hR₀⟩ := hn₀ n ((le_max_left _ _).trans hn)
  refine ⟨max R₀ 1,fun R hR hr => ?_⟩
  obtain ⟨m₀,hm₀⟩ := hR₀ R ((le_max_left _ _).trans hR) hr
  refine ⟨m₀,fun s τ hs hs' hτ hτ' K m P step hm hp => ?_⟩
  obtain ⟨I,hI,𝒯,hc',hs₁⟩ := hm₀ s τ hs hs' hτ hτ' K m P step hm hp
  norm_num only [Nat.cast_ofNat] at hs₁
  refine ⟨I,hI,𝒯,hc',?_,d',hs₁⟩
  have hs₂ : Cap.Static 𝒯 d' ((n:ℝ)^(-((1+1:ℕ):ℝ))) := by
    obtain ⟨bad,hbad,hmean,hgood⟩ := hs₁.high
    exact ⟨⟨bad,hbad,hmean.trans (Real.rpow_le_rpow_of_exponent_le hn₀' (by norm_num)),
      hgood⟩,hs₁.low⟩
  have hp' := hn₁ n ((le_max_right _ _).trans hn) (cost := Real.exp (-((n:ℝ)^κ)^b))
    (keep := Real.exp (-((n:ℝ)^κ)^β))
    ((le_max_right _ _).trans hR) (𝒯 := 𝒯)
  rw [Nat.cast_one] at hp'
  refine hp' ?_ hs₂ hc'
  intro x
  exact ⟨(mem_filter.mp x.property).2.1,(mem_Icc.mp (mem_filter.mp x.property).1).2 0⟩

/-- The version of `Joint.column_change` with the fixed-time estimates on suborders.
The parameter choices are unchanged. -/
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
  obtain ⟨d,D,n₁,h₁⟩ := h₁ η hη hη₁' C₀ c₁ C₁ hc₁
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
  obtain ⟨I,hi,𝒯,ht,hp,hs'₁⟩ := h₁ s τ hs hs' hτ hτ' K m P step ((le_max_right _ _).trans hm') hP
  have hi' := h₀ s hs hs' K m P step ((le_max_left _ _).trans hm') hP I 𝒯 _ ⟨ht,hs'₁⟩
    (signal_amp hN h.ne _)
  exact hi'.outcome h hφ hR₀ hκ hδ hδc hδ' hA hr hJ hseed' ht hp
    (gain_small hP hY hτ' ((le_max_right _ _).trans hm))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
