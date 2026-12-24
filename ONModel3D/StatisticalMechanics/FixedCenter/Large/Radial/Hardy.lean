module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Weight
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The one-variable inequality with a free parameter. The weight on the left
has two powers of the length less than the cost, which matches the growth of
the inverse of the weight near zero, uniform-phase-diagram/arm/radial.md, lines
122–131. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory Set

variable {n : ℕ} {R κ : ℝ} {W V : ℝ → ℝ}

theorem exp_two_le : Real.exp 2 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h2]
  nlinarith only [h, Real.exp_pos 1]

/-- The weighted function at one length. -/
theorem weight_mul_le (hR : 2 ≤ R) (hW : Continuous W) (hV : Continuous V)
    (hd : ∀ r, HasDerivAt W (r * V r) r) {θ r : ℝ} (hθ : 0 < θ) (hr0 : 0 < r) (hr : r ≤ R) :
    r ^ (n + 2) * Real.exp (κ * r - r ^ 2 / 2) * |W r| ≤
      50 * (θ + cost n R W V / θ) * ((r + 2) ^ (n + 3) * Real.exp (κ * r - r ^ 2 / 4)) := by
  let E := cost n R W V
  have hE : 0 ≤ E := cost_nonneg (by linarith only [hR])
  have hEθ : 0 ≤ E / θ := div_nonneg hE hθ.le
  obtain ⟨s, hs1, hs2, hs⟩ := exists_small (n := n) hR hW hV
  have h8 := exp_two_le
  have h1 : |W s| ≤ θ / 2 + 40 * (E / θ) := by
    have e1 : W s ^ 2 ≤ 80 * E := hs.trans (mul_le_mul_of_nonneg_right (by linarith only [h8]) hE)
    have e2 : |W s| ≤ θ / 2 + W s ^ 2 / (2 * θ) := by
      rw [← sq_abs, ← sub_nonneg, show θ / 2 + |W s| ^ 2 / (2 * θ) - |W s| =
        (θ - |W s|) ^ 2 / (2 * θ) by field_simp; ring]
      positivity
    refine e2.trans (add_le_add_right ?_ _)
    calc W s ^ 2 / (2 * θ) ≤ 80 * E / (2 * θ) := div_le_div_of_nonneg_right e1 (by positivity)
      _ = 40 * (E / θ) := by field_simp; ring
  have hP : (1 : ℝ) ≤ r + 2 := by linarith only [hr0]
  have hPr : r ^ (n + 2) ≤ (r + 2) ^ (n + 2) := pow_le_pow_left₀ hr0.le (by linarith only) _
  have hP1 : (1 : ℝ) ≤ (r + 2) ^ (n + 2) := one_le_pow₀ hP
  have hq : Real.exp (κ * r - r ^ 2 / 2) ≤ Real.exp (κ * r - r ^ 2 / 4) :=
    Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg r])
  rcases le_total r s with hrs | hrs
  · have h2 := abs_sub_le (n := n) (R := R) hW hV hd hr0.le hrs (by linarith only [hs2, hR])
      (c := r ^ (n + 2) * Real.exp (-2)) (l := θ) (by positivity) hθ fun u hu => by
        refine mul_le_mul (pow_le_pow_left₀ hr0.le hu.1 _) (Real.exp_le_exp.mpr ?_)
          (Real.exp_pos _).le (pow_nonneg (hr0.le.trans hu.1) _)
        nlinarith only [hu.2, hs2, hr0.trans_le hu.1]
    have h3 : |W r| ≤ |W s| + |W s - W r| := by
      have := abs_sub_abs_le_abs_sub (W r) (W s)
      rw [abs_sub_comm] at this
      linarith only [this]
    have h4 : r ^ (n + 2) * (E / (2 * (θ * (r ^ (n + 2) * Real.exp (-2))))) ≤ 4 * (E / θ) := by
      have e1 : r ^ (n + 2) * (E / (2 * (θ * (r ^ (n + 2) * Real.exp (-2))))) =
          Real.exp 2 / 2 * (E / θ) := by
        rw [Real.exp_neg]
        field_simp
      rw [e1]
      exact mul_le_mul_of_nonneg_right (by linarith only [h8]) hEθ
    have h5 : r ^ (n + 2) * |W r| ≤ (r + 2) ^ (n + 2) * (50 * (θ + E / θ)) := by
      have hrn : 0 ≤ r ^ (n + 2) := by positivity
      have e1 := mul_le_mul_of_nonneg_left (h3.trans (add_le_add h1 h2)) hrn
      have e2 : r ^ (n + 2) * (θ / 2 + 40 * (E / θ) + θ * s / 2) ≤
          (r + 2) ^ (n + 2) * (2 * θ + 40 * (E / θ)) := by
        refine mul_le_mul hPr ?_ (by positivity) (by positivity)
        nlinarith only [hs2, hθ]
      have e3 : 4 * (E / θ) ≤ (r + 2) ^ (n + 2) * (4 * (E / θ)) :=
        le_mul_of_one_le_left (by positivity) hP1
      have e4 : 0 ≤ (r + 2) ^ (n + 2) * (48 * θ + 6 * (E / θ)) := by positivity
      nlinarith only [e1, e2, e3, e4, h4]
    have h6 : (r + 2) ^ (n + 2) ≤ (r + 2) ^ (n + 3) := pow_le_pow_right₀ hP (by omega)
    calc r ^ (n + 2) * Real.exp (κ * r - r ^ 2 / 2) * |W r| =
          Real.exp (κ * r - r ^ 2 / 2) * (r ^ (n + 2) * |W r|) := by ring
      _ ≤ Real.exp (κ * r - r ^ 2 / 4) * ((r + 2) ^ (n + 3) * (50 * (θ + E / θ))) :=
          mul_le_mul hq (h5.trans (mul_le_mul_of_nonneg_right h6 (by positivity)))
            (by positivity) (Real.exp_pos _).le
      _ = _ := by ring
  · have h2 := abs_sub_le (n := n) (R := R) hW hV hd (by linarith only [hs1]) hrs hr
      (c := Real.exp (-(r ^ 2 / 2))) (l := θ * Real.exp (r ^ 2 / 4)) (Real.exp_pos _)
        (by positivity) fun u hu => by
        have e1 : (1 : ℝ) ≤ u ^ (n + 2) := one_le_pow₀ (by linarith only [hs1, hu.1])
        refine le_trans (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_left (Real.exp_pos _).le e1)
        nlinarith only [hu.1, hu.2, hs1]
    have h3 : |W r| ≤ |W s| + |W r - W s| := by
      have := abs_sub_abs_le_abs_sub (W r) (W s)
      linarith only [this]
    have hx1 : (1 : ℝ) ≤ Real.exp (r ^ 2 / 4) := Real.one_le_exp (by positivity)
    have h4 : E / (2 * (θ * Real.exp (r ^ 2 / 4) * Real.exp (-(r ^ 2 / 2)))) =
        Real.exp (r ^ 2 / 4) * (E / θ / 2) := by
      have e1 : Real.exp (r ^ 2 / 4) * Real.exp (r ^ 2 / 4) * Real.exp (-(r ^ 2 / 2)) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
        ring_nf
      rw [div_eq_iff (by positivity)]
      calc E = (Real.exp (r ^ 2 / 4) * Real.exp (r ^ 2 / 4) * Real.exp (-(r ^ 2 / 2))) * E := by
            rw [e1, one_mul]
        _ = _ := by field_simp
    have h5 : |W r| ≤ Real.exp (r ^ 2 / 4) * ((r + 2) * (50 * (θ + E / θ))) := by
      have e1 := h3.trans (add_le_add h1 h2)
      rw [show cost n R W V = E from rfl, h4] at e1
      have e2 : θ / 2 + 40 * (E / θ) ≤ Real.exp (r ^ 2 / 4) * (θ / 2 + 40 * (E / θ)) :=
        le_mul_of_one_le_left (by positivity) hx1
      have e3 : θ / 2 + 40 * (E / θ) + θ * r / 2 + E / θ / 2 ≤ (r + 2) * (50 * (θ + E / θ)) := by
        nlinarith only [mul_nonneg hr0.le hθ.le, mul_nonneg hr0.le hEθ, hθ, hEθ]
      have e4 := mul_le_mul_of_nonneg_left e3 (Real.exp_pos (r ^ 2 / 4)).le
      nlinarith only [e1, e2, e4]
    have h7 : Real.exp (κ * r - r ^ 2 / 2) * Real.exp (r ^ 2 / 4) = Real.exp (κ * r - r ^ 2 / 4) := by
      rw [← Real.exp_add]
      ring_nf
    calc r ^ (n + 2) * Real.exp (κ * r - r ^ 2 / 2) * |W r| ≤
          (r + 2) ^ (n + 2) * Real.exp (κ * r - r ^ 2 / 2) *
            (Real.exp (r ^ 2 / 4) * ((r + 2) * (50 * (θ + E / θ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hPr (Real.exp_pos _).le) h5 (abs_nonneg _)
            (by positivity)
      _ = 50 * (θ + E / θ) * ((r + 2) ^ (n + 3) *
            (Real.exp (κ * r - r ^ 2 / 2) * Real.exp (r ^ 2 / 4))) := by ring
      _ = _ := by rw [h7]

/-- The remaining weight is dominated by a Gaussian. -/
theorem weight_le (n : ℕ) {κ : ℝ} {r : ℝ} (hr : 0 ≤ r) :
    (r + 2) ^ (n + 3) * Real.exp (κ * r - r ^ 2 / 4) ≤
      (n + 3).factorial * Real.exp (2 + 2 * (κ + 1) ^ 2) * Real.exp (-(1 / 8) * r ^ 2) := by
  have h1 := Real.pow_div_factorial_le_exp (r + 2) (by linarith only [hr]) (n + 3)
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))] at h1
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
  rw [mul_comm (Real.exp (r + 2)), mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
  nlinarith only [sq_nonneg (r - 4 * (κ + 1))]

/-- The one-variable inequality with a constant independent of the largest length. -/
theorem exists_hardy (n : ℕ) (κ : ℝ) : ∃ A : ℝ, 0 < A ∧ ∀ (R : ℝ) (W V : ℝ → ℝ), 2 ≤ R →
    Continuous W → Continuous V → (∀ r, HasDerivAt W (r * V r) r) → ∀ θ : ℝ, 0 < θ →
      ∫ r in (0 : ℝ)..R, r ^ (n + 2) * Real.exp (κ * r - r ^ 2 / 2) * |W r| ≤
        A * (θ + cost n R W V / θ) := by
  let B : ℝ := (n + 3).factorial * Real.exp (2 + 2 * (κ + 1) ^ 2)
  have hB : 0 < B := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Real.exp_pos _)
  have hg : Integrable fun r : ℝ => Real.exp (-(1 / 8) * r ^ 2) :=
    integrable_exp_neg_mul_sq (by norm_num)
  let G := ∫ r : ℝ, Real.exp (-(1 / 8) * r ^ 2)
  have hG : 0 < G := integral_exp_pos hg
  refine ⟨50 * B * G, by positivity, fun R W V hR hW hV hd θ hθ => ?_⟩
  let D := 50 * (θ + cost n R W V / θ)
  have hD : 0 ≤ D := by
    have := cost_nonneg (n := n) (W := W) (V := V) (by linarith only [hR] : 0 ≤ R)
    positivity
  have hR0 : 0 ≤ R := by linarith only [hR]
  have h1 : ∫ r in (0 : ℝ)..R, r ^ (n + 2) * Real.exp (κ * r - r ^ 2 / 2) * |W r| ≤
      ∫ r in (0 : ℝ)..R, D * B * Real.exp (-(1 / 8) * r ^ 2) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hR0 (Continuous.intervalIntegrable
      (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun r hr => ?_
    refine (weight_mul_le hR hW hV hd hθ hr.1 hr.2.le).trans ?_
    rw [mul_assoc D]
    exact mul_le_mul_of_nonneg_left (weight_le n hr.1.le) hD
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hR0]
  have h2 : ∫ r in Ioc 0 R, Real.exp (-(1 / 8) * r ^ 2) ≤ G :=
    setIntegral_le_integral hg (ae_of_all _ fun r => (Real.exp_pos _).le)
  refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg hD hB.le)).trans (le_of_eq ?_)
  simp only [D]
  ring


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
