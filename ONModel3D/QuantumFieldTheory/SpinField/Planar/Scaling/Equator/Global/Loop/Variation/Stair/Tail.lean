module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Stair.Band
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The discarded straight-ray cost is nonnegative and bounded.
Removing a single dyadic shell leaves the same cost at twice the
radius, multiplied by exactly one half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Stair

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Corner

def tail (S : Finset Sweep.Site → ℝ) (β r : ℝ) := r * ∫ x in Ioi r, Lo S β x

variable {S : Finset Sweep.Site → ℝ} {b : ℕ → ℝ} {M B D r β x : ℝ}

theorem tail_nonneg (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hr : 0 < r) (β : ℝ) : 0 ≤ tail S β r :=
  mul_nonneg hr.le (integral_nonneg (Lo_nonneg hs.submod hs.site he β))

theorem estimate (hc : Potential.Power.Corner (Lo S) B D) (hβ : β ∈ Ioc 0 B)
    (hr : 0 < r) :
    IntegrableOn (Lo S β) (Ioi r) ∧ tail S β r ≤ D := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hr).const_mul D
  have hp : ∀ᵐ x ∂volume.restrict (Ioi r), ‖Lo S β x‖ ≤ D * x^(-2:ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h := hr.trans hx
    rw [Real.norm_eq_abs, rpow_neg h.le, rpow_two, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos h),
      mul_comm]
    exact hc.bound β hβ x h
  refine ⟨hi.mono' (measurable_Lo S β).aestronglyMeasurable hp, ?_⟩
  have h := norm_integral_le_of_norm_le hi hp
  rw [Real.norm_eq_abs, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hr,
    show (-2:ℝ)+1 = -1 by norm_num, rpow_neg_one, neg_div_neg_eq, div_one] at h
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) hr.le).trans_eq
    (by rw [mul_left_comm, mul_inv_cancel₀ hr.ne', mul_one])

theorem compare (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hc : Potential.Power.Corner (Lo S) B D) (hβ : β ∈ Ioc 0 B)
    (hr : 0 < r) (hx : x ∈ Ico r (2*r)) :
    tail S β x ≤ 2 * tail S β r := by
  have hn := Lo_nonneg hs.submod hs.site he β
  have hu := setIntegral_mono_set (estimate hc hβ hr).1 (.of_forall hn)
    (Ioi_subset_Ioi hx.1).eventuallySubset
  exact (mul_le_mul hx.2.le hu (integral_nonneg hn) (mul_pos two_pos hr).le).trans_eq
    (mul_assoc _ _ _)

theorem split (hs : StripEntropy S M) (he : ExteriorDecay S) (hb : Potential.Aperture b B)
    (hc : Potential.Power.Corner (Lo S) B D) (j : ℕ) (m : ℤ) :
    tail S (b j) (2^m) ≤ band S b j m + tail S (b j) (2^(m+1)) / 2 := by
  have hi (m : ℤ) := (estimate hc (hb.valid j) (show 0 < (2:ℝ)^m by positivity)).1
  have h := intervalIntegral.integral_interval_add_Ioi (hi m) (hi (m+1))
  unfold tail
  rw [← h, mul_add]
  refine add_le_add (pays hs he j m) ?_
  rw [double]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Stair
end
