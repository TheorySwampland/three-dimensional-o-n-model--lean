module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Start.Order

/-! The initial terminal estimate in slow/junction.md, through the sum over orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Filter

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The tests before the first report. For each order the weight is the
intersection over its mirrors. All orders together retain a stretched
exponential bound on the lost mass. -/
theorem start (h : Setting β ν i j) (hs : StartAtom i j ν) : TerminalStart i j ν := by
  classical
  intro a ha ha'
  obtain ⟨A₀, h₀⟩ := hs a ha ha'
  refine ⟨max 0 A₀, fun A hA => ?_⟩
  have ha₀ := le_of_max_le_left hA
  obtain ⟨κ₀, hκ₀, h₁⟩ := h₀ A (le_of_max_le_right hA)
  refine ⟨κ₀, hκ₀, fun κ hκ hκ' => ?_⟩
  obtain ⟨δ, hδ, η₁, hη₁, h₂⟩ := h₁ κ hκ hκ'
  refine ⟨δ/2, half_pos hδ, η₁, hη₁, fun η hη hη' C₀ => ?_⟩
  obtain ⟨n₀, h₃⟩ := h₂ η hη hη' C₀
  obtain ⟨n₁, h₄⟩ := (Start.order_cost hκ hδ A).exists_forall_of_atTop
  refine ⟨max n₀ n₁, fun n hn => ?_⟩
  obtain ⟨R₀, h₅⟩ := h₃ n (le_of_max_le_left hn)
  obtain ⟨hlarge, hsum⟩ := h₄ n (le_of_max_le_right hn)
  refine ⟨max R₀ 1, fun R hR hrec s hu hu' => ?_⟩
  let S := slab s ((n:ℝ)^(-a)) R
  let L := firstOrder κ n
  let J := lastOrder A R
  let Q := scaled i j ν R S
  have hQ := tame_scaled (ν := ν) (by have := h.lower; omega : 2 ≤ N.val) h.ne R S
  have hatom := h₅ R (le_of_max_le_left hR) hrec s hu hu'
  have hc (r : ℕ) : ∃ ζ : SpinConfiguration N → ℝ, Start.Event ζ ∧
      (L ≤ r → r ≤ J → Start.Valid ν A L R r Q δ ζ) := by
    by_cases hr : L ≤ r ∧ r ≤ J
    · have htest (p : ↥(planes S A R r)) : ∃ ζ, Start.Atom ν A L R r p.val Q δ ζ := by
        obtain ⟨ζ, hm, hv, ht, hh⟩ := hatom r hr.1 hr.2 p.val p.property
        exact ⟨ζ, ⟨hm, hv⟩, ht, fun f hf =>
          hh f hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2⟩
      obtain ⟨ζ, hz⟩ := Start.order hQ ha₀ (le_of_max_le_right hR) (hlarge r hr.1) htest
      exact ⟨ζ, hz.1, fun _ _ => hz⟩
    exact ⟨fun _ => 1, ⟨measurable_const, fun _ => Or.inr rfl⟩,
      fun h₁ h₂ => False.elim (hr ⟨h₁,h₂⟩)⟩
  choose ζ hz using hc
  refine ⟨ζ, fun r => (hz r).1.measurable, fun r => (hz r).1.value, ?_,
    fun r hr hr' f hm hv ht hf hl => ?_⟩
  · exact (sum_le_sum fun r hr =>
      ((hz r).2 (mem_Icc.mp hr).1 (mem_Icc.mp hr).2).2.1).trans (hsum J)
  · exact ((hz r).2 hr hr').2.2 f ⟨hm,hv,ht,hf,hl⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
