module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Absorb
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.TotalPrice

/-! Direct angular estimate for each of the four velocity terms, with arbitrary measurable record coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open MeasureTheory Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {s t C D K : ℝ}
  {ν : Measure (Snapshot N V E)} [IsProbabilityMeasure ν]
  {b : Profile N V E → Side E → ℝ}

theorem estimate_base (P : Ready G t C) (hD : Shift.Entropy ν (G.snap s)
    (D * t ^ 2 * Fintype.card V)) (hd : Fill.Degree G)
    (ht : Small t) (hs : 0 < s) (hs' : s ≤ 1)
    (hK : 1 ≤ K) (hK' : K ≤ t ^ (-0.00005 : ℝ))
    (hq : ∀ᵐ x ∂ν, Flow.Bounded K x.1)
    (hT : ∀ᵐ x ∂ν, ∀ i, G.T x.1 s x.2 true i ≤ 2)
    (p k : Bool) (hb : Measurable b) (hi : Integrable (square G s t p k b) ν) :
    |∫ x, ∑ i, b (View.record G s x) i * observe G s (Velocity.word G p k i) x ∂ν| ≤
      72 * multiplier t * (∫ x, square G s t p k b x ∂ν) +
        (2 * D + C) * t ^ (0.5005 : ℝ) * Fintype.card V := by
  obtain ⟨hn, hp⟩ := P.payment hd ht hs hs' hD hK hq hT hb hi
  exact settle ht hK hK' hn hp (weighted_test hs ht hD hb hi)

theorem estimate (P : Ready G t C) (hD : Shift.Entropy ν (G.snap s)
    (D * t ^ 2 * Fintype.card V)) (hd : Fill.Degree G)
    (ht : Small t) (hs : 0 < s) (hs' : s ≤ 1)
    (hK : 1 ≤ K) (hK' : K ≤ t ^ (-0.00005 : ℝ))
    (hq : ∀ᵐ x ∂ν, Flow.Bounded K x.1)
    (hT : ∀ᵐ x ∂ν, ∀ i, G.T x.1 s x.2 true i ≤ 2)
    (p k : Bool) (hb : Measurable b) (hi : Integrable (square G s t p k b) ν) :
    |∫ x, ∑ i, b (View.record G s x) i * observe G s (Velocity.word G p k i) x ∂ν| ≤
      t ^ (0.00015 : ℝ) * (∫ x, square G s t p k b x ∂ν) +
        (2 * D + C) * t ^ (0.5005 : ℝ) * Fintype.card V := by
  refine (estimate_base P hD hd ht hs hs' hK hK' hq hT p k hb hi).trans ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_right ht.payment_le
    (integral_nonneg (square_nonneg G s t p k b))) _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
