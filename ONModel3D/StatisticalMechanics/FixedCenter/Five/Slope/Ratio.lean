module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Quotient
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Conditional mean gaps, pointwise density differences and truncated
logarithmic slopes on the unit share. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open MeasureTheory Set

local notation "U" => Set.Icc (0 : ℝ) 1

/-- Difference of the mean shares of the two conditional distributions. -/
def gap (p ρ : ℝ → ℝ) : ℝ := (∫ r in U, r * p r) - ∫ r in U, r * ρ r

/-- Two probability densities related by the ratio R. The reference density
has common upper and reciprocal bounds B. -/
structure Ratio (B : ℝ) (p ρ R : ℝ → ℝ) : Prop where
  bound : 1 ≤ B
  cont : ContinuousOn ρ U
  lower : ∀ r ∈ U, 1 ≤ B * ρ r
  upper : ∀ r ∈ U, ρ r ≤ B
  mass : (∫ r in U, ρ r) = 1
  total : (∫ r in U, p r) = 1
  eq : ∀ r ∈ U, p r = R r * ρ r

/-- A coefficient independent of all volumes and positions. -/
def factor (B : ℝ) (K : ℕ) : ℝ := 2097152 * B ^ 5 * (1 + (K:ℝ)) ^ 6

namespace Ratio

variable {R R' F F' ρ p : ℝ → ℝ} {B H L : ℝ} {K : ℕ}

theorem pos (h : Ratio B p ρ R) : 0 < B := one_pos.trans_le h.bound

theorem base_pos (h : Ratio B p ρ R) {r : ℝ} (hr : r ∈ U) : 0 < ρ r :=
  pos_of_mul_pos_right (one_pos.trans_le (h.lower r hr)) h.pos.le

theorem cont_p (h : Ratio B p ρ R) (hr : ContinuousOn R U) : ContinuousOn p U :=
  (hr.mul h.cont).congr (fun r hx => h.eq r hx)

theorem mass_eq (h : Ratio B p ρ R) : (∫ r in U, R r * ρ r) = 1 := by
  exact (setIntegral_congr_fun measurableSet_Icc (fun r hr => (h.eq r hr).symm)).trans h.total

theorem area_le (h : Ratio B p ρ R) (hc : Cut R R' F F' H) :
    area R' ≤ 2 * B ^ 2 * gap p ρ := by
  have he : (∫ r in U, r * (R r * ρ r)) = ∫ r in U, r * p r :=
    setIntegral_congr_fun measurableSet_Icc fun r hr => by rw [h.eq r hr]
  have ha := covariance_bound h.cont h.lower h.mass hc.full hc.slope h.mass_eq
  rw [he] at ha
  exact ha

theorem gap_nonneg (h : Ratio B p ρ R) (hc : Cut R R' F F' H) : 0 ≤ gap p ρ := by
  have := h.pos
  exact nonneg_of_mul_nonneg_right (hc.area_nonneg.trans (h.area_le hc)) (by positivity)

theorem endpoints (h : Ratio B p ρ R) (hc : Cut R R' F F' H) : R 0 ≤ 1 ∧ 1 ≤ R 1 := by
  have hl : (∫ r in U, R 0 * ρ r) ≤ ∫ r in U, R r * ρ r :=
    integral_unit_mono (continuousOn_const.mul h.cont) (hc.full.cont.mul h.cont)
      fun r hr => mul_le_mul_of_nonneg_right
        (hc.mono (left_mem_Icc.mpr zero_le_one) hr hr.1) (h.base_pos hr).le
  have hu : (∫ r in U, R r * ρ r) ≤ ∫ r in U, R 1 * ρ r :=
    integral_unit_mono (hc.full.cont.mul h.cont) (continuousOn_const.mul h.cont)
      fun r hr => mul_le_mul_of_nonneg_right
        (hc.mono hr (right_mem_Icc.mpr zero_le_one) hr.2) (h.base_pos hr).le
  rw [integral_const_mul, h.mass, mul_one, h.mass_eq] at hl hu
  exact ⟨hl,hu⟩

theorem derivative (h : Ratio B p ρ R) (hc : Cut R R' F F' (B*H))
    (hp : QuotientBound (K+K) B (B * Real.exp (-K)) F F') {x : ℝ} (hx : x ∈ U) :
    |F' x| ≤ factor B K * (gap p ρ + H + Real.exp (-K)) := by
  have hb := h.pos
  have hhead : |F 0| ≤ 1 := by
    rw [hc.initial, abs_of_pos (hc.pos _ (left_mem_Icc.mpr zero_le_one))]
    exact (h.endpoints hc).1
  have h1 : B ≤ 2 * B ^ 2 := by nlinarith only [h.bound]
  have h2 := nonneg_of_mul_nonneg_right hc.tail_nonneg hb
  have h3 : area R' + B*H + B*Real.exp (-K) ≤
      2 * B ^ 2 * (gap p ρ + H + Real.exp (-K)) := by
    linarith only [h.area_le hc, mul_le_mul_of_nonneg_right h1 h2,
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-K)).le]
  refine (hc.derivative hp h.bound (by positivity) hhead hx).trans ?_
  exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by unfold factor; ring)

end Ratio

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
