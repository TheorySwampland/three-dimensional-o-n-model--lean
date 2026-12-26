module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Local.Initial
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Local.Order
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Start.Result

/-! The initial mirror bound comes from the empty segment of a face protocol. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Report

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem Combined.atom (h : Combined i j ν) (hset : Setting β ν i j) : StartAtom i j ν := by
  intro a ha _
  obtain ⟨γ,hγ,η₁,hη₁,hface⟩ := Screen.faces_exist hset
  obtain ⟨A₀,_,h₀⟩ := h a ha
  refine ⟨A₀,fun A hA => ?_⟩
  obtain ⟨κ₀,hκ₀,h₁⟩ := h₀ A hA
  refine ⟨κ₀,hκ₀,fun κ hκ hκ' => ?_⟩
  obtain ⟨δ,hδ,h₂⟩ := h₁ κ hκ hκ'
  obtain ⟨D,_,η₂,hη₂,h₃⟩ := h₂ γ hγ
  refine ⟨δ,hδ,min η₁ η₂,by positivity,fun η hη hη' C₀ => ?_⟩
  obtain ⟨c,hc,C,R₁,hf⟩ := hface η hη (le_min_iff.mp hη').1 C₀
  obtain ⟨d,n₀,h₄⟩ := h₃ η hη (le_min_iff.mp hη').2 C₀ c C hc 1
  refine ⟨n₀,fun n hn => ?_⟩
  obtain ⟨R₂,h₅⟩ := h₄ n hn
  refine ⟨max R₁ R₂,fun R hR hrec s hs hs' => ?_⟩
  obtain ⟨_,hL,hw,hw',m₀,h₆⟩ := h₅ R (le_of_max_le_right hR) hrec
  obtain ⟨K,P,step,hP⟩ := hf R (le_of_max_le_left hR) hrec s _ 1 hs hs'
    hw (hw'.trans (by norm_num)) one_pos le_rfl (m₀+1) (by omega)
  have ht := h₆ s 1 hs hs' one_pos le_rfl K (m₀+1) P step (by omega) hP
  intro S L Q r hr hl p hp
  have hshort : Short P step D R r p 0 0 :=
    ⟨fun k hk => False.elim (Nat.not_lt_zero _ hk),.inl ⟨rfl,rfl⟩⟩
  have hi := ht r hr hl p 0 0 (possible_of_mem hp) hshort
  obtain ⟨ζ,hζ,ht,hf⟩ := hi.initial hset ((by norm_num : 2 ≤ 288).trans (hL.trans hr))
  exact ⟨ζ,hζ.measurable,hζ.value,ht,fun f hm hv ht hz hl => hf f ⟨hm,hv,ht,hz,hl⟩⟩

theorem Combined.start (h : Combined i j ν) (hset : Setting β ν i j) :
    TerminalStart i j ν :=
  Terminal.start hset (h.atom hset)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
