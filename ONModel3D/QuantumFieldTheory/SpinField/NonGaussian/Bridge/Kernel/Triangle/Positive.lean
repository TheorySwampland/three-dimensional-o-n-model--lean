module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Triangle.Shift

/-! The two-leg Gram lower bound of `switch/identity.md` following (5).
It gives strict positivity of every fixed-site arm coefficient directly
from the positive two-point denominator and a remote displacement ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm

open Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (beta_pos)
open scoped Topology

theorem finite_visit_lower {I E : Type} [Fintype I] [Fintype E]
    (g : Graph I E) (a x b : I) :
    response g 1 a x ^ 2 * response g 1 x b ^ 2 ≤
      pairResponse g 1 a b x * response g 1 a b := by
  have h := fourier_pair_le g.charge g.nonneg (evaluation a / evaluation x)
    (evaluation b / evaluation x)
  rw [div_mul_div_comm, ← sq, div_div_div_cancel_right] at h
  rw [response_comm g 1 x b, response_comm g 1 a b]
  simpa only [response_one, pairResponse_eq, Pi.one_apply, Real.sqrt_one, one_mul,
    Graph.weaken_one] using h

theorem visitMoment_lower {β : ℝ} (hβ : 0 ≤ β) (x b : Site) :
    spinTwoPoint (freeState β) x ^ 2 * spinTwoPoint (freeState β) (b - x) ^ 2 ≤
      visitMoment (freeState β) x b * spinTwoPoint (freeState β) b := by
  have hx := tendsto_freeResponse hβ eventually_subset_box 0 x
  have hb := tendsto_freeResponse hβ eventually_subset_box 0 b
  rw [sub_zero] at hx hb
  refine le_of_tendsto_of_tendsto ((hx.pow 2).mul
    ((tendsto_freeResponse hβ eventually_subset_box x b).pow 2))
    ((tendsto_freePairResponse hβ eventually_subset_box x b).mul hb) ?_
  filter_upwards [eventually_subset_box {0, x, b}] with n hn
  have h0 : (0 : Site) ∈ box n := hn (by simp)
  have hi : x ∈ box n := hn (by simp)
  have hj : b ∈ box n := hn (by simp)
  rw [freeResponse, dite_eq_left ⟨h0,hi⟩, freeResponse, dite_eq_left ⟨hi,hj⟩,
    freePairResponse, dite_eq_left ⟨h0,hj,hi⟩, freeResponse, dite_eq_left ⟨h0,hj⟩]
  exact finite_visit_lower (freeGraph hβ (box n)) _ _ _

variable {β : ℝ} [IsBoundaryPhase β] {P : Site → ℝ}

theorem IsVisit.sq_le (hP : IsVisit β P) (x : Site) :
    spinTwoPoint (freeState β) x ^ 2 ≤ P x := by
  obtain ⟨b,hb,hshift⟩ := boundary_shift_sequence β
  have ht := ((hshift (-x)).pow 2).const_mul (spinTwoPoint (freeState β) x ^ 2)
  rw [one_pow, mul_one] at ht
  refine le_of_tendsto_of_tendsto ht ((hP x).comp hb) ?_
  filter_upwards with n
  have hp := spinTwoPoint_pos (beta_pos (β := β)) (b n)
  simp only [Function.comp_apply, ← sub_eq_add_neg]
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (pow_pos hp 2) hp]
  exact (mul_le_mul_of_nonneg_right (visitMoment_lower beta_pos.le x (b n)) hp.le).trans_eq
    (by ring)

theorem IsVisit.pos (hP : IsVisit β P) (x : Site) : 0 < P x :=
  (pow_pos (spinTwoPoint_pos beta_pos x) 2).trans_le (hP.sq_le x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm
end
