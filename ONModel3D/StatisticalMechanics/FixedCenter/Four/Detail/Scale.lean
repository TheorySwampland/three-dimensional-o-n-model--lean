module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail.Step
import Mathlib.Tactic

/-! Dyadic block sizes for a prescribed power of the small parameter.
We keep both comparisons to control the strength of a probe and the
amplification of earlier errors in the block test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail

open Filter

variable {u z α q d p m δ C A B L : ℝ} {k : ℕ}

structure Scale (u z : ℝ) (k : ℕ) where
  i : ℕ
  fits : i ≤ k + 2
  upper : (2:ℝ)^i ≤ (u ^ z)⁻¹
  lower : 1 / (2:ℝ)^i ≤ 2 * u ^ z

theorem eventually_scale (hu : 0 < u) (hu' : u ≤ 1) (hz : 0 ≤ z) :
    ∀ᶠ k in atTop, Nonempty (Scale u z k) := by
  have hp := Real.rpow_pos_of_pos hu z
  have hx := Real.rpow_le_one hu.le hu' hz
  obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near ((one_le_inv₀ hp).mpr hx) (one_lt_two (α := ℝ))
  have hl : 1 / (2:ℝ)^i ≤ 2 * u ^ z := by
    rw [div_le_iff₀ (by positivity)]
    have h := mul_lt_mul_of_pos_right hi' hp
    rw [inv_mul_cancel₀ hp.ne', pow_succ] at h
    linarith only [h]
  filter_upwards [eventually_ge_atTop i] with k hk
  exact ⟨i, by omega, hi, hl⟩

theorem decrease (hu : 0 < u) (hu' : u ≤ 1) (h : q ≤ d) : u ^ d ≤ u ^ q :=
  Real.rpow_le_rpow_of_exponent_ge hu hu' h

theorem Scale.strength_le (s : Scale u z k) (hu : 0 < u) :
    strength s.i ^ 2 ≤ u ^ (2 * z) := by
  have hp := Real.rpow_pos_of_pos hu z
  have hi : 0 ≤ strength s.i := by unfold strength; positivity
  have he : strength s.i = 1 / 8 * (1 / (2:ℝ)^s.i) := by
    unfold strength
    field_simp
  have hv : strength s.i ≤ u ^ z := by linarith only [he, s.lower, hp]
  rw [mul_comm (2:ℝ), Real.rpow_mul hu.le, Real.rpow_two]
  exact pow_le_pow_left₀ hi hv _

theorem Scale.block_mul (s : Scale u z k) (hu : 0 < u) (hu' : u ≤ 1)
    (hm : 0 ≤ m) (hδ : 0 ≤ δ) (hδ' : δ ≤ u ^ d)
    (hp : 0 ≤ p) (hp' : p ≤ 2 * u ^ α) (he : q + 2*z ≤ α + d) :
    ((2:ℝ)^s.i)^2 * (p * (m * u ^ d + δ)) ≤ 2 * (m + 1) * u ^ q := by
  have hs := s.upper
  calc
    _ ≤ ((u ^ z)⁻¹)^2 * (2 * u ^ α * (m * u ^ d + u ^ d)) := by gcongr
    _ = 2 * (m + 1) * u ^ (α + d - 2*z) := by
      rw [Real.rpow_sub hu, Real.rpow_add hu, mul_comm (2:ℝ) z, Real.rpow_mul hu.le, Real.rpow_two]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (decrease hu hu' (by linarith only [he])) (by positivity)

/-- The constant propagated by a single binary test. -/
def cost (C A B L : ℝ) : ℝ :=
  2 * price C * (2 * (A+1) + 2 * (B+1)) + 2 * L

theorem cost_nonneg (hC : 0 < C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L) :
    0 ≤ cost C A B L := by
  have := price_nonneg hC
  unfold cost
  positivity

theorem Scale.cost_le (s : Scale u z k) (hu : 0 < u) (hu' : u ≤ 1)
    {b γ e : ℝ} (hC : 0 < C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hd : δ ≤ u ^ d) (he : δ ≤ u ^ e)
    (hp : 0 ≤ p) (hp' : p ≤ 2 * u ^ α) (hb : 0 ≤ b) (hb' : b ≤ 2 * u ^ γ)
    (hx : q + 2*z ≤ α + d) (hy : q + 2*z ≤ γ + e) (L : ℝ) :
    2 * price C * ((2:ℝ)^s.i)^2 * (p * (A * u ^ d + δ) + b * (B * u ^ e + δ)) +
      2 * (L * u ^ q) ≤ cost C A B L * u ^ q := by
  rw [cost, add_mul, mul_assoc 2 L]
  refine add_le_add ?_ le_rfl
  rw [mul_assoc (2 * price C), mul_assoc (2 * price C), mul_add, add_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (s.block_mul hu hu' hA hδ hd hp hp' hx) (s.block_mul hu hu' hB hδ he hb hb' hy))
    (mul_nonneg zero_le_two (price_nonneg hC))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail
end
