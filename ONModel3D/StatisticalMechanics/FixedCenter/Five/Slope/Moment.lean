module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Range
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity

/-! The logarithmic slope may have a large denominator correction. Integrating
the derivative of R^(2-ℓ) removes that correction for every 1 < ℓ < 2,
centerstep/heat.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open MeasureTheory Set

local notation "U" => Set.Icc (0 : ℝ) 1

variable {R R' F F' ρ p g : ℝ → ℝ} {B H L d ℓ : ℝ} {K : ℕ}

theorem power_change {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hl : 1 < ℓ) :
    a ^ ℓ * b = (a*b) ^ (ℓ-1) * (a*b) * b ^ (1-ℓ) := by
  have h1 : a ^ ℓ = a ^ (ℓ-1) * a := by
    have hh := Real.rpow_add_of_nonneg ha (sub_nonneg.mpr hl.le) zero_le_one
    simpa only [sub_add_cancel, Real.rpow_one] using hh
  have h2 : b^(ℓ-1) * b^(1-ℓ) = 1 := by
    rw [← Real.rpow_add hb, show ℓ-1+(1-ℓ) = 0 by ring, Real.rpow_zero]
  rw [h1, Real.mul_rpow ha hb.le]
  linear_combination -(a^(ℓ-1)*a*b) * h2

theorem Cut.slope_integral (h : Cut R R' F F' H) (hl : 1 < ℓ) (hu : ℓ < 2)
    (hL : R 1 - R 0 ≤ L) :
    (∫ r in U, R' r * R r ^ (1-ℓ)) ≤ L ^ (2-ℓ) / (2-ℓ) := by
  have hp : 0 < 2-ℓ := sub_pos.mpr hu
  have hr : ContinuousOn (fun r => R r ^ (1-ℓ)) U :=
    h.full.cont.rpow_const fun r hr => .inl (h.pos r hr).ne'
  have hc : Regular (fun r => R r ^ (2-ℓ))
      (fun r => (2-ℓ) * (R' r * R r ^ (1-ℓ))) := by
    refine ⟨continuousOn_const.mul (h.full.slope.mul hr), fun x hx => ?_⟩
    refine ((h.full.deriv x hx).rpow_const (p := 2-ℓ) (.inl (h.pos _ hx).ne')).congr_deriv ?_
    rw [show 2-ℓ-1 = 1-ℓ by ring]
    ring
  have h0 : 0 < R 0 := h.pos _ (left_mem_Icc.mpr zero_le_one)
  have h1 : 0 ≤ R 1 - R 0 := sub_nonneg.mpr
    (h.mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one)
  have h2 := Real.rpow_add_le_add_rpow h0.le h1 hp.le (show 2-ℓ ≤ 1 by linarith)
  rw [add_sub_cancel] at h2
  rw [le_div_iff₀ hp, mul_comm, ← integral_const_mul, hc.integral_unit]
  exact (sub_le_iff_le_add'.mpr h2).trans (Real.rpow_le_rpow h1 hL hp.le)

namespace Ratio

theorem power_le (h : Ratio B p ρ R) (hc : Cut R R' F F' H)
    (hl : 1 < ℓ) {x a : ℝ} (hx : x ∈ U) (ha : 0 ≤ a) (he : a * R x = max 0 (F' x))
    (hL : |F' x| ≤ L) :
    a ^ ℓ * p x ≤ B * L ^ (ℓ-1) * (R' x * R x ^ (1-ℓ)) := by
  have hn := hc.pos _ hx
  have h1 := (abs_nonneg _).trans hL
  have h2 : max 0 (F' x) ≤ R' x := max_le (hc.slope _ hx) (hc.discard _ hx)
  have h3 : max 0 (F' x) ≤ L := max_le h1 ((le_abs_self _).trans hL)
  have h4 := Real.rpow_le_rpow (le_max_left (0:ℝ) (F' x)) h3 (sub_nonneg.mpr hl.le)
  rw [h.eq x hx, ← mul_assoc, power_change ha hn hl, he, mul_comm B, mul_assoc _ B,
    mul_comm B, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul h4 h2 (le_max_left _ _) (by positivity)) (by positivity)) (h.upper _ hx)
      (h.base_pos hx).le (mul_nonneg (mul_nonneg (by positivity) (hc.slope _ hx)) (by positivity))

theorem moment (h : Ratio B p ρ R) (hc : Cut R R' F F' (B*H))
    (hp : QuotientBound (K+K) B (B * Real.exp (-K)) F F')
    (hl : 1 < ℓ) (hu : ℓ < 2) (hd : 0 < d) (hg : ContinuousOn g U)
    (he : ∀ x ∈ U, d * g x * R x = max 0 (F' x)) :
    (∫ x in U, g x ^ ℓ * p x) ≤ (2 * B / (2-ℓ)) * size B K p ρ H / d ^ ℓ := by
  let L := 2 * size B K p ρ H
  have hs := h.size_nonneg hc K
  have hL : 0 ≤ L := mul_nonneg zero_le_two hs
  have hb := h.pos
  have h1 (x : ℝ) (hx : x ∈ U) : 0 ≤ d * g x :=
    nonneg_of_mul_nonneg_left ((he x hx).symm ▸ le_max_left _ _) (hc.pos _ hx)
  have h2 (x : ℝ) (hx : x ∈ U) : 0 ≤ g x := nonneg_of_mul_nonneg_right (h1 x hx) hd
  have h3 : ContinuousOn (fun x => g x ^ ℓ * p x) U :=
    (hg.rpow_const (fun _ _ => .inr (by linarith))).mul (h.cont_p hc.full.cont)
  have h4 : ContinuousOn (fun x => R' x * R x ^ (1-ℓ)) U :=
    hc.full.slope.mul (hc.full.cont.rpow_const fun x hx => .inl (hc.pos _ hx).ne')
  have h5 : L ^ (ℓ-1) * L ^ (2-ℓ) = L := by
    rw [← Real.rpow_add_of_nonneg hL (by linarith) (by linarith),
      show ℓ-1+(2-ℓ) = 1 by ring, Real.rpow_one]
  rw [le_div_iff₀ (by positivity), mul_comm _ (d ^ ℓ), ← integral_const_mul]
  calc
    _ ≤ ∫ x in U, B * L ^ (ℓ-1) * (R' x * R x ^ (1-ℓ)) := by
      refine integral_unit_mono (continuousOn_const.mul h3) (continuousOn_const.mul h4) fun x hx => ?_
      rw [← mul_assoc, ← Real.mul_rpow hd.le (h2 _ hx)]
      exact h.power_le hc hl hx (h1 _ hx) (he _ hx) ((h.derivative hc hp hx).trans
        (show size B K p ρ H ≤ L by unfold L; linarith))
    _ ≤ B * L ^ (ℓ-1) * (L ^ (2-ℓ) / (2-ℓ)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hc.slope_integral hl hu (h.spread hc hp)) (by positivity)
    _ = _ := by
      rw [← mul_div_assoc, mul_assoc B, h5]
      unfold L
      ring

end Ratio

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
