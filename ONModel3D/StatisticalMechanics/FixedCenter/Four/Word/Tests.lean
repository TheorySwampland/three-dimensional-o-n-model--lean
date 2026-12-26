module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Divisor

/-! The actual scalar test and integrability of the auxiliary angular moments. -/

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

theorem weighted_test (hs : 0 < s) (ht : Small t)
    (hD : Shift.Entropy ν (G.snap s) (D * t ^ 2 * Fintype.card V))
    (hb : Measurable b) (hi : Integrable (square G s t p k b) ν) :
    tiltSize t * |∫ x, weighted G s p k b x ∂ν| ≤
      D * t ^ 2 * Fintype.card V + ∫ x, paid G s t p k b x ∂ν := by
  let w (r : Profile N V E) (i : Side E) := tiltSize t * b r i
  have hw : Measurable w := Measurable.of_eval fun i =>
    measurable_const.mul ((measurable_pi_apply i).comp hb)
  have hi' (i : Side E) : Integrable (fun x => w (View.record G s x) i) ν :=
    (integrable_coefficient ht hb hi i).const_mul (tiltSize t)
  have h := (View.projects G hs).cosine (Velocity.word G p k) hD hw hi'
  simp only [w, abs_mul, abs_of_pos ht.tilt_pos, mul_assoc (tiltSize t), ← Finset.mul_sum,
    integral_const_mul] at h
  exact h

theorem integrable_momentSum (hs : 0 < s) (hb : Measurable b) (p k : Bool) (t : ℝ)
    (η : Side E → XY.Charge (Table V E)) (d : ℕ) :
    Integrable (momentSum G s t p k b η d) ν :=
  integrable_finsetSum _ fun i _ => (View.projects G hs).integrable_power _
    (measurable_offer _ hb) (η i) d

theorem momentSum_le (hs : 0 < s) (ht : Small t) (hb : Measurable b) (p k : Bool)
    (η : Side E → XY.Charge (Table V E)) :
    (∫ x, momentSum G s t p k b η 2 x ∂ν) ≤
      t ^ (0.1181 : ℝ) * (∫ x, momentSum G s t p k b η 1 x ∂ν) +
      t ^ (-0.2363 : ℝ) * ∫ x, momentSum G s t p k b η 4 x ∂ν := by
  have hi := integrable_momentSum (G := G) (ν := ν) hs hb p k t η
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi 1).const_mul _) ((hi 4).const_mul _)]
  refine integral_mono (hi 2) (((hi 1).const_mul _).add ((hi 4).const_mul _)) fun x => ?_
  simp only [momentSum, pow_one, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => ht.interpolate (response_nonneg G hs ht p k b x (η i))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
