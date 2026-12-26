module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside.Definition
import Mathlib.Tactic

/-! A comparison with the doubled Gaussian variance gives the tails
of the two types of centered planar variables. The leaf threshold is
scaled by the square root of the time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside

open MeasureTheory Finset
open Four.Stream
open scoped ENNReal

open Four.Normal (gauss pdf integral_gauss integrable_gauss_iff integral_pdf integrable_pdf pdf_pos)

variable {v L : ℝ}

private theorem pdf_double (hv : 0 < v) (z : ℂ) :
    pdf v 0 z = 2 * Real.exp (-(‖z‖ ^ 2 / (4 * v))) * pdf (2 * v) 0 z := by
  have he : -(‖z‖ ^ 2 / (4 * v)) + -‖z‖ ^ 2 / (2 * (2 * v)) = -‖z‖ ^ 2 / (2 * v) := by
    ring
  unfold Normal.pdf
  simp only [sub_zero]
  rw [mul_mul_mul_comm (2 : ℝ), ← Real.exp_add, he]
  have := Real.pi_pos
  field_simp

theorem gaussian_tail (hv : 0 < v) {r : ℝ} (hr : 0 ≤ r) :
    (gauss v 0).real {z | r < ‖z‖} ≤ 2 * Real.exp (-(r ^ 2 / (4 * v))) := by
  let S := {z : ℂ | r < ‖z‖}
  let c := 2 * Real.exp (-(r ^ 2 / (4 * v)))
  have hc : 0 ≤ c := by unfold c; positivity
  have hm : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  have hi := (integrable_gauss_iff hv 0 (S.indicator (fun _ => (1 : ℝ)))).mp
    ((integrable_const _).indicator hm)
  have hv' : 0 < 2 * v := by positivity
  rw [← integral_indicator_one hm, integral_gauss hv]
  refine (integral_mono hi ((integrable_pdf hv' 0).const_mul c) fun z => ?_).trans_eq ?_
  · dsimp only [smul_eq_mul]
    by_cases h : z ∈ S
    · rw [Set.indicator_of_mem h, mul_one, pdf_double hv]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg ?_)) zero_le_two) (pdf_pos hv' _ _).le
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hr (le_of_lt h) _) (by positivity)
    rw [Set.indicator_of_notMem h, mul_zero]
    exact mul_nonneg hc (pdf_pos hv' _ _).le
  rw [integral_const_mul, integral_pdf hv', mul_one]

theorem center_tail (hv : 0 < v) (hL : 0 ≤ L) :
    (gauss v 0).real {z | L / 4 < ‖z‖} ≤ 2 * Real.exp (-(decay v) * L ^ 2) := by
  refine (gaussian_tail hv (by positivity : 0 ≤ L / 4)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  rw [neg_mul]
  apply neg_le_neg
  refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg L)).trans_eq ?_
  ring

theorem leaf_tail (β : ℝ) (hv : 0 < v) (hL : 0 ≤ L) :
    (gauss v 0).real {z | Real.sqrt v * L / 2 < ‖z‖} ≤
      2 * Real.exp (-(decay β) * L ^ 2) := by
  refine (gaussian_tail hv (by positivity : 0 ≤ Real.sqrt v * L / 2)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  rw [neg_mul]
  apply neg_le_neg
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg L)).trans_eq ?_
  rw [div_pow, mul_pow, Real.sq_sqrt hv.le]
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside
end
