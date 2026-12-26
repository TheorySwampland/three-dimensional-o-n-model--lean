module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Tests

/-! The price of the shifted second moments at the two matched field strengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side corner)
open Five.Change (Moment)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  {G : Graph N V E} {s t C D K : ℝ}
  {ν : Measure (Snapshot N V E)} {p k : Bool} {b : Profile N V E → Side E → ℝ}
variable [IsProbabilityMeasure ν]
variable [DecidableEq V] [DecidableEq E]

theorem Ready.second (P : Ready G t C) (ht : Small t) (hs : 0 < s) (hs' : s ≤ 1)
    (hD : Shift.Entropy ν (G.snap s) (D * t ^ 2 * Fintype.card V))
    (hb : Measurable b) (hi : Integrable (square G s t p k b) ν)
    {η : Side E → XY.Charge (Table V E)} (hη : Family G η 1 24) :
    (∫ x, momentSum G s t p k b η 2 x ∂ν) ≤
      2 * t ^ (-1.4992 : ℝ) * (D * t ^ 2 * Fintype.card V + C * t ^ 2 * Fintype.card V +
        ∫ x, paid G s t p k b x ∂ν) := by
  have h₁ := P.1 hη hs hs'
  have h₄ := P.2 hη.square hs hs'
  have ht₁ : (t ^ (1.6173 : ℝ)) ^ (2 / 1.6173 : ℝ) = t ^ 2 := by
    rw [← Real.rpow_mul ht.pos.le]
    norm_num
  have ht₄ : (t ^ (1.2629 : ℝ)) ^ (2 / 1.2629 : ℝ) = t ^ 2 := by
    rw [← Real.rpow_mul ht.pos.le]
    norm_num
  rw [ht₁] at h₁
  rw [ht₄] at h₄
  have g := View.projects G hs
  have hm := measurable_offer t hb
  have ho := offer_nonneg ht b
  have hi' := integrable_offer ht hb hi
  refine ht.second (momentSum_le (G := G) (ν := ν) hs ht hb p k η) ?_ ?_
  · simp only [momentSum, pow_one]
    exact g.budget (Velocity.word G p k) η hD hm ho hi' _ h₁
  exact g.fourth (Velocity.word G p k) η hD hm ho hi'
    (Real.rpow_pos_of_pos ht.pos (1.2629 : ℝ)).le h₄

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
