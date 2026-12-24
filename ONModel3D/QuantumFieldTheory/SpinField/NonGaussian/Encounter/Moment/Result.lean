module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Moment.Limit

/-! The marked version of the second estimate of
`large-charge/encounter.md` (3), from the finite one-site and
ordered-visit inequalities of `large-charge/jointgate.md`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter

open Filter MeasureTheory StatisticalMechanics
open scoped Topology

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε C A B : ℝ}
  {m L R : ℕ} {Λ : Finset Site}

variable (β) in
/-- A single functional per finite box, with total mass the probability
weight of the same-sign connection and a fixed factor twelve in the
one-site lower bound. -/
def Marked (ν : ProbabilityMeasure (SpinConfiguration 2)) (R m : ℕ)
    (A B : ℝ) (Λ : Finset Site) : Prop :=
  ∃ W : (Sample → ℝ) →ₗ[ℝ] ℝ, Upper ν R m A B W ∧
    W 1 = eventMass β ν R Λ ∧ markedMass β ν R Λ ≤ 12 * W (count (box R))

theorem Marked.compare (h : Marked β ν R m A B Λ) (hν : IsFreeBoundaryState β ν)
    (hc : ScaleChoice ε m L) (hC : 1 ≤ C) (ha : 0 < A) (hb : 0 < B) (hR : 1 ≤ R)
    (hr : Charge.Regular (Charge.mass ν) ε C R) :
    (markedMass β ν R Λ / Charge.mass ν R)^2 ≤ 144 * factor m L A B C * eventMass β ν R Λ := by
  obtain ⟨W,hu,hw,hl⟩ := h
  have hp := Charge.mass_pos hν R
  have hs := hu.first hν hc hC ha hb hR hr
  rw [hw] at hs
  have hn := markedMass_nonneg (β := β) ν R Λ
  refine (pow_le_pow_left₀ (div_nonneg hn hp.le)
    (div_le_div_of_nonneg_right hl hp.le) 2).trans ?_
  rw [mul_div_assoc, mul_pow]
  exact (mul_le_mul_of_nonneg_left hs (sq_nonneg (12 : ℝ))).trans_eq (by ring)

theorem compare_limit (hν : IsFreeBoundaryState β ν)
    (hc : ScaleChoice ε m L) (hC : 1 ≤ C) (ha : 0 < A) (hb : 0 < B) (hR : 1 ≤ R)
    (hr : Charge.Regular (Charge.mass ν) ε C R)
    (h : ∀ Λ : Finset Site, box R ⊆ Λ → Marked β ν R m A B Λ) :
    (Charge.overlap ν R / Charge.mass ν R)^2 ≤
      144 * factor m L A B C * Charge.gap ν R := by
  refine le_of_tendsto_of_tendsto
    (((tendsto_markedMass hν R).div_const _).pow 2)
    ((tendsto_eventMass hν R).const_mul _) ?_
  filter_upwards [eventually_subset_box (box R)] with n hn
  exact (h _ hn).compare hν hc hC ha hb hR hr

theorem criterion_of_marked (hν : IsFreeBoundaryState β ν)
    (he : 0 < ε) (hC : 1 ≤ C)
    (h : ∀ m : ℕ, Odd m → 3 ≤ m → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ R : ℕ, 1 ≤ R → ∀ Λ : Finset Site, box R ⊆ Λ → Marked β ν R m A B Λ) :
    Charge.EncounterBound ν ε C := by
  obtain ⟨m,L,hc⟩ := exists_scale he
  obtain ⟨A,B,ha,hb,hbnd⟩ := h m hc.odd hc.three
  exact ⟨144 * factor m L A B C, mul_pos (by norm_num) (factor_pos hc hC ha _),
    (eventually_ge_atTop 1).mono fun R hr hreg =>
      compare_limit hν hc hC ha hb hr hreg (hbnd R hr)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter
end
