module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum.Strong
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two moments in the strong-source comparison from local
contact and shell estimates. The outer radius may grow arbitrarily
slowly once the change of pairing has been measured in units of L. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum

open Filter Real Set MeasureTheory
open scoped Topology

/-- The difference inside the local chart is small in its radius R.
Outside that chart the truncated pairing can be zero and the flat
pairing decays in the observation radius r. -/
structure Shell (f g : ℝ → ℝ) (L R K c η : ℝ) : Prop where
  left : Measurable f
  right : Measurable g
  decay : ∀ r > 0, r ^ 6 * |f r| ≤ K * exp (-c * r)
  change : ∀ r > 0, L * |f r - g r| ≤
    K * exp (-c * max R r) * (r ^ (η - 5) + 1)

variable {f g : ℝ → ℝ} {L R K c η : ℝ}

def majorant (c η r : ℝ) : ℝ :=
  (r ^ (η - 1) + r ^ 4) * exp (-(c / 2) * r)

theorem integrable_majorant (hc : 0 < c) (hη : 0 < η) :
    IntegrableOn (majorant c η) (Ioi 0) := by
  have h₁ := integrableOn_rpow_mul_exp_neg_mul_rpow
    (show -1 < η - 1 by linarith only [hη]) one_pos (half_pos hc)
  have h₂ := integrableOn_rpow_mul_exp_neg_mul_rpow
    (show -1 < (↑(4 : ℕ) : ℝ) by norm_num) one_pos (half_pos hc)
  unfold majorant
  simpa only [add_mul, Pi.add_def, Real.rpow_one, Real.rpow_natCast] using h₁.add h₂

namespace Shell

theorem change_le (h : Shell f g L R K c η) (hK : 0 ≤ K) (hc : 0 < c)
    {r : ℝ} (hr : 0 < r) :
    L * fourth f g r ≤ K * exp (-(c / 2) * R) * majorant c η r := by
  have he : exp (-c * max R r) ≤ exp (-(c / 2) * R) * exp (-(c / 2) * r) := by
    rw [← exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (le_max_left R r) hc.le,
      mul_le_mul_of_nonneg_left (le_max_right R r) hc.le]
  have hp := (h.change r hr).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he hK) (add_nonneg (rpow_pos_of_pos hr _).le zero_le_one))
  have hrp : r ^ 4 * r ^ (η - 5) = r ^ (η - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]
    congr 1
    norm_num
    ring
  rw [fourth, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ r ^ 4)).trans_eq ?_
  rw [majorant, ← hrp]
  ring

theorem plane (h : Shell f g L R K c η) (hL : 0 < L) (hK : 0 ≤ K)
    (hc : 0 < c) (hη : 0 < η) : Plane f g := by
  have hf := h.left
  have hg := h.right
  refine ⟨hf, hg, ?_, ?_⟩
  · refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul K).mono'
      (show Measurable (sixth f) by unfold sixth; fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [sixth, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ r ^ 6 * |f r|)]
    exact h.decay _ hr
  · refine (((integrable_majorant hc hη).const_mul
      (K * exp (-(c / 2) * R))).div_const L).mono'
      (show Measurable (fourth f g) by unfold fourth; fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold fourth; positivity : 0 ≤ fourth f g r)]
    exact (le_div_iff₀' hL).mpr (h.change_le hK hc hr)

theorem high_le (h : Shell f g L R K c η) (hL : 0 < L) (hK : 0 ≤ K)
    (hc : 0 < c) (hη : 0 < η) :
    (∫ r in Ioi (0 : ℝ), sixth f r) ≤ K * ∫ r in Ioi (0 : ℝ), exp (-c * r) := by
  rw [← integral_const_mul]
  exact setIntegral_mono_on (h.plane hL hK hc hη).high
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul K) measurableSet_Ioi h.decay

theorem fourth_le (h : Shell f g L R K c η) (hL : 0 < L) (hK : 0 ≤ K)
    (hc : 0 < c) (hη : 0 < η) :
    L * (∫ r in Ioi (0 : ℝ), fourth f g r) ≤
      K * exp (-(c / 2) * R) * ∫ r in Ioi (0 : ℝ), majorant c η r := by
  rw [← integral_const_mul, ← integral_const_mul]
  exact setIntegral_mono_on ((h.plane hL hK hc hη).change.const_mul _)
    ((integrable_majorant hc hη).const_mul _) measurableSet_Ioi (fun _ => h.change_le hK hc)

end Shell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum
