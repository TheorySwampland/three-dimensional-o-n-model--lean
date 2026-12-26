module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Local.Order

/-! The common screened family, with both static estimates and the prescribed losses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Report Filter

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem Combined.cap (h : Combined i j ν) (hset : Setting β ν i j) : Cap.Input i j ν := by
  intro a ha _
  obtain ⟨A₀,hA₀,h₀⟩ := h a ha
  refine ⟨A₀,fun A hA => ?_⟩
  obtain ⟨κ₀,hκ₀,h₁⟩ := h₀ A hA
  refine ⟨κ₀,hκ₀,fun κ hκ hκ' => ?_⟩
  obtain ⟨δ,hδ,h₂⟩ := h₁ κ hκ hκ'
  refine ⟨δ/2,half_pos hδ,fun γ hγ => ?_⟩
  obtain ⟨D,hD,η₁,hη₁,h₃⟩ := h₂ γ hγ
  refine ⟨η₁,hη₁,fun η hη hη' C₀ c C hc p => ?_⟩
  obtain ⟨B,hB⟩ := Joint.sum_pow hκ (A+2+D) p
  have he := Joint.sum_exp hκ (A+2+D) (half_pos hδ) (half_lt_self hδ)
  obtain ⟨n₁,h₄⟩ := (hB.and he).exists_forall_of_atTop
  obtain ⟨d,n₂,h₅⟩ := h₃ η hη hη' C₀ c C hc B
  refine ⟨A+2+D,d,max n₁ n₂,fun n hn => ?_⟩
  obtain ⟨hb,he⟩ := h₄ n (le_of_max_le_left hn)
  obtain ⟨R₀,h₆⟩ := h₅ n (le_of_max_le_right hn)
  refine ⟨R₀,fun R hR hrec => ?_⟩
  obtain ⟨hR,hL,_,_,m₀,h₇⟩ := h₆ R hR hrec
  refine ⟨m₀,fun s τ hs hs' hτ hτ' K m P step hm hface => ?_⟩
  have h₈ := h₇ s τ hs hs' hτ hτ' K m P step hm hface
  have hsep : Separate i j ν P step A D δ B d (firstOrder κ n) (lastOrder A R) R := by
    intro r hr hl v hv
    exact (h₈ r hr hl _ _ _ hv.possible hv.segment).interval
  exact collect hface (by have := hset.lower; omega) hset.ne (by linarith) hD hR hL hsep
    (he _) (hb _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
