module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A weighted inequality in one length. A function is controlled by its
derivative and its values where the length is of order one, although both
are weighted by the fourth power of the length,
uniform-phase-diagram/arm/radial.md, lines 122–131. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory Set

/-- The bump on lengths of order one as a function of one length. -/
def hat (r : ℝ) : ℝ := max 0 (1 - 2 * |r ^ 2 / 2 - 3 / 2|)

theorem continuous_hat : Continuous hat := by
  unfold hat
  fun_prop

theorem hat_nonneg (r : ℝ) : 0 ≤ hat r := le_max_left _ _

theorem hat_ge {r : ℝ} (h1 : 8 / 5 ≤ r) (h2 : r ≤ 9 / 5) : 1 / 2 ≤ hat r := by
  refine le_trans ?_ (le_max_right _ _)
  have h3 : |r ^ 2 / 2 - 3 / 2| ≤ 1 / 4 := abs_le.mpr
    ⟨by nlinarith only [h1], by nlinarith only [h1, h2]⟩
  linarith only [h3]

/-- The weighted square of a function and of its derivative. -/
def cost (n : ℕ) (R : ℝ) (W V : ℝ → ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..R, r ^ (n + 4) * Real.exp (-(r ^ 2 / 2)) * (V r ^ 2 + hat r * W r ^ 2)

variable {n : ℕ} {R : ℝ} {W V : ℝ → ℝ}

theorem cost_integrand_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ r ^ (n + 4) * Real.exp (-(r ^ 2 / 2)) * (V r ^ 2 + hat r * W r ^ 2) := by
  have := hat_nonneg r
  positivity

theorem continuous_cost (hW : Continuous W) (hV : Continuous V) : Continuous fun r =>
    r ^ (n + 4) * Real.exp (-(r ^ 2 / 2)) * (V r ^ 2 + hat r * W r ^ 2) := by
  have := continuous_hat
  fun_prop

theorem cost_nonneg (hR : 0 ≤ R) : 0 ≤ cost n R W V :=
  intervalIntegral.integral_nonneg hR fun _ hr => cost_integrand_nonneg hr.1

/-- Restriction of the cost to a smaller interval. -/
theorem integral_le_cost (hW : Continuous W) (hV : Continuous V) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ R) :
    ∫ r in x..y, r ^ (n + 4) * Real.exp (-(r ^ 2 / 2)) * (V r ^ 2 + hat r * W r ^ 2) ≤
      cost n R W V := by
  have hc := continuous_cost (n := n) hW hV
  refine intervalIntegral.integral_mono_interval hx hxy hy ?_ (hc.intervalIntegrable _ _)
  exact (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun r hr =>
    cost_integrand_nonneg hr.1.le)

/-- A point of the middle interval where the function is controlled. -/
theorem exists_small (hR : 2 ≤ R) (hW : Continuous W) (hV : Continuous V) :
    ∃ s : ℝ, 8 / 5 ≤ s ∧ s ≤ 9 / 5 ∧ W s ^ 2 ≤ 10 * Real.exp 2 * cost n R W V := by
  obtain ⟨s, hs, hm⟩ := (isCompact_Icc (a := (8 / 5 : ℝ)) (b := 9 / 5)).exists_isMinOn
    (nonempty_Icc.mpr (by norm_num)) (hW.pow 2).continuousOn
  refine ⟨s, hs.1, hs.2, ?_⟩
  have h1 := integral_le_cost (n := n) (R := R) hW hV (x := 8 / 5) (y := 9 / 5) (by norm_num)
    (by norm_num) (by linarith only [hR])
  have h2 : ∫ _ in (8 / 5 : ℝ)..(9 / 5), Real.exp (-2) / 2 * W s ^ 2 ≤
      ∫ r in (8 / 5 : ℝ)..(9 / 5), r ^ (n + 4) * Real.exp (-(r ^ 2 / 2)) *
        (V r ^ 2 + hat r * W r ^ 2) := by
    refine intervalIntegral.integral_mono_on (by norm_num) (by simp)
      ((continuous_cost hW hV).intervalIntegrable _ _) fun r hr => ?_
    have e1 : W s ^ 2 ≤ W r ^ 2 := hm hr
    have e2 := hat_ge hr.1 hr.2
    have e3 : (1 : ℝ) ≤ r ^ (n + 4) := one_le_pow₀ (by linarith only [hr.1])
    have e4 : Real.exp (-2) ≤ Real.exp (-(r ^ 2 / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hr.1, hr.2])
    have e5 : 1 / 2 * W s ^ 2 ≤ V r ^ 2 + hat r * W r ^ 2 :=
      (mul_le_mul e2 e1 (sq_nonneg _) (hat_nonneg r)).trans (le_add_of_nonneg_left (sq_nonneg _))
    calc Real.exp (-2) / 2 * W s ^ 2 = 1 * Real.exp (-2) * (1 / 2 * W s ^ 2) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul e3 e4 (Real.exp_pos _).le (by positivity)) e5
        (by positivity) (by positivity)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  have h3 := h2.trans h1
  have h4 : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
  have h5 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos 2).le
  have h6 : Real.exp 2 * ((9 / 5 - 8 / 5) * (Real.exp (-2) / 2 * W s ^ 2)) = W s ^ 2 / 10 := by
    linear_combination (W s ^ 2 / 10) * h4
  rw [h6] at h5
  linarith only [h5]

/-- The increment of the function between two lengths. -/
theorem abs_sub_le (hW : Continuous W) (hV : Continuous V)
    (hd : ∀ r, HasDerivAt W (r * V r) r) {x y c l : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ R)
    (hc : 0 < c) (hl : 0 < l) (hb : ∀ r ∈ Icc x y, c ≤ r ^ (n + 2) * Real.exp (-(r ^ 2 / 2))) :
    |W y - W x| ≤ l * y / 2 + cost n R W V / (2 * (l * c)) := by
  have hi : Continuous fun r => r * V r := continuous_id.mul hV
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (hi.intervalIntegrable _ _)]
  refine (intervalIntegral.abs_integral_le_integral_abs hxy).trans ?_
  have hg : Continuous fun r => l / 2 + (r ^ (n + 4) * Real.exp (-(r ^ 2 / 2)) *
      (V r ^ 2 + hat r * W r ^ 2)) / (2 * (l * c)) :=
    continuous_const.add ((continuous_cost hW hV).div_const _)
  have h1 : ∫ r in x..y, |r * V r| ≤ ∫ r in x..y, (l / 2 + (r ^ (n + 4) *
      Real.exp (-(r ^ 2 / 2)) * (V r ^ 2 + hat r * W r ^ 2)) / (2 * (l * c))) := by
    refine intervalIntegral.integral_mono_on hxy (hi.abs.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _) fun r hr => ?_
    have hr0 : 0 ≤ r := hx.trans hr.1
    have e1 : c * (r * V r) ^ 2 ≤ r ^ (n + 4) * Real.exp (-(r ^ 2 / 2)) *
        (V r ^ 2 + hat r * W r ^ 2) := by
      calc c * (r * V r) ^ 2 ≤ r ^ (n + 2) * Real.exp (-(r ^ 2 / 2)) * (r * V r) ^ 2 :=
            mul_le_mul_of_nonneg_right (hb r hr) (sq_nonneg _)
        _ = r ^ (n + 4) * Real.exp (-(r ^ 2 / 2)) * V r ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
          (mul_nonneg (hat_nonneg r) (sq_nonneg _))) (by positivity)
    have e2 : |r * V r| ≤ l / 2 + c * (r * V r) ^ 2 / (2 * (l * c)) := by
      have e3 : c * (r * V r) ^ 2 / (2 * (l * c)) = |r * V r| ^ 2 / (2 * l) := by
        rw [sq_abs]
        field_simp
      rw [e3, ← sub_nonneg, show l / 2 + |r * V r| ^ 2 / (2 * l) - |r * V r| =
        (l - |r * V r|) ^ 2 / (2 * l) by field_simp; ring]
      positivity
    refine e2.trans (add_le_add_right ?_ _)
    exact div_le_div_of_nonneg_right e1 (by positivity)
  refine h1.trans ?_
  rw [intervalIntegral.integral_add (by simp)
    (((continuous_cost hW hV).div_const _).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_div, smul_eq_mul]
  refine add_le_add ?_ (div_le_div_of_nonneg_right (integral_le_cost hW hV hx hxy hy) (by positivity))
  nlinarith only [mul_nonneg hl.le hx]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
