module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Marginal

/-! Uniform information bound for any one group of probes against an independent exact record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open MeasureTheory LeeYang Moderate PhaseDiagram

theorem exists_independent {N : ℕ+} {a b : Fin N} (hab : a ≠ b) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (h s p l : ℝ), 0 ≤ s → s ≤ 1 → 0 < h → h ≤ 1 →
    0 < p → p ≤ 1 → Record.ripple N k h ≤ p → (s + h) ^ 2 ≤ Real.sqrt p →
    ∀ F ∈ Record.readings hab, ∀ (hc : Continuous F) (hl : ∀ t, |l * F t| ≤ 1 / 2),
    let E := Information.Expectation.prior (Record.lattice β a b k s h)
    let B := (Information.group E (Information.continuous_signal hc) (fun _ _ => hl _)).rebase E
    let H := dyadicAction β a b k s h
    ∑ ω, coin p ω * mean H (fun τ =>
      B.entropy (record hab (Record.continuous_dyadicAction β a b k s h) (chosen ω) τ)) ≤
      C * (Fintype.card (DyadicTorus k) : ℝ) * p * (1 + Real.log p ^ 2) * Real.sqrt (p + l ^ 2) := by
  obtain ⟨C,hC,hreg⟩ := Record.exists_regular hab hβ
  refine ⟨entropyConstant C, entropyConstant_pos hC, ?_⟩
  intro k h s p l hs hs1 hh hh1 hp hp1 hr he F hF hc hl
  have hm : Model hab β s h (single (DyadicTorus k) p) 0 p C :=
    ⟨hs,hs1,hh,hh1,⟨fun _ => hp,fun _ => hp1⟩,hp,hp1,hr,he,
      (intensity_single hab p (Record.continuous_dyadicAction β a b k s h)).le,
      hC,hreg k s h hs hs1 hh hh1⟩
  exact hm.independent_bound hF hc hl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end
