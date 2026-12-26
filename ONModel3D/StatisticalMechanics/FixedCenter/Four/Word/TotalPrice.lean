module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Point
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Site

/-! The two shifted second moments pay for the integral of the auxiliary field. -/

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

theorem integral_payment_point (hd : Fill.Degree G) (ht : Small t) (hs : 0 < s) (hK : 1 ≤ K)
    (hq : ∀ᵐ x ∂ν, Flow.Bounded K x.1) (hT : ∀ᵐ x ∂ν, ∀ i, G.T x.1 s x.2 true i ≤ 2)
    (hb : Measurable b) (hi : Integrable (square G s t p k b) ν) :
    (∫ x, paid G s t p k b x ∂ν) ≤ 36 * tolerance t * (∫ x, square G s t p k b x ∂ν) +
      12 * price t K * ((∫ x, momentSum G s t p k b (shifted G p false) 2 x ∂ν) +
        ∫ x, momentSum G s t p k b (shifted G p true) 2 x ∂ν) := by
  have h₀ := integrable_momentSum (G := G) (ν := ν) hs hb p k t (shifted G p false) 2
  have h₁ := integrable_momentSum (G := G) (ν := ν) hs hb p k t (shifted G p true) 2
  have h₂ : Integrable (fun x => momentSum G s t p k b (shifted G p false) 2 x +
      momentSum G s t p k b (shifted G p true) 2 x) ν := h₀.add h₁
  rw [← integral_add h₀ h₁, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul _) (h₂.const_mul _)]
  refine integral_mono_ae (integrable_paid hs ht hb hi)
    ((hi.const_mul _).add (h₂.const_mul _)) ?_
  filter_upwards [hq, hT] with x hx hx'
  exact payment_point hd ht hs hK hx hx' p k b

theorem Ready.payment (P : Ready G t C) (hd : Fill.Degree G) (ht : Small t) (hs : 0 < s)
    (hs' : s ≤ 1) (hD : Shift.Entropy ν (G.snap s) (D * t ^ 2 * Fintype.card V))
    (hK : 1 ≤ K) (hq : ∀ᵐ x ∂ν, Flow.Bounded K x.1)
    (hT : ∀ᵐ x ∂ν, ∀ i, G.T x.1 s x.2 true i ≤ 2)
    (hb : Measurable b) (hi : Integrable (square G s t p k b) ν) :
    0 ≤ D * t ^ 2 * Fintype.card V + C * t ^ 2 * Fintype.card V +
      (∫ x, paid G s t p k b x ∂ν) ∧
    (∫ x, paid G s t p k b x ∂ν) ≤ 36 * tolerance t * (∫ x, square G s t p k b x ∂ν) +
      48 * price t K * t ^ (-1.4992 : ℝ) *
        (D * t ^ 2 * Fintype.card V + C * t ^ 2 * Fintype.card V +
          ∫ x, paid G s t p k b x ∂ν) := by
  have h₀ := P.second ht hs hs' hD hb hi (shifted_family hd p false)
  have h₁ := P.second ht hs hs' hD hb hi (shifted_family hd p true)
  constructor
  · apply nonneg_of_mul_nonneg_right _ (mul_pos zero_lt_two
      (Real.rpow_pos_of_pos ht.pos (-1.4992 : ℝ)))
    exact le_trans (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _) h₀
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add h₀ h₁)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) (ht.price_nonneg K))
  refine (integral_payment_point hd ht hs hK hq hT hb hi).trans ?_
  refine add_le_add_right (h₂.trans_eq ?_) _
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
