module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Shell
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Weighted sums over the lattice of bounded random variables whose means decay
faster than every power. They converge almost surely and have all moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Sign

open MeasureTheory
open Twist (weight_pos summable_inv_four)
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Bounded nonnegative variables on the sites with rapidly decaying means. -/
structure IsRapid (μ : Measure Ω) (X : Site → Ω → ℝ) (B : ℝ) : Prop where
  measurable : ∀ y, Measurable (X y)
  nonneg : ∀ y ω, 0 ≤ X y ω
  le : ∀ y ω, X y ω ≤ B
  decay : ∀ k : ℕ, ∃ C : ℝ, ∀ y, Twist.weight y ^ k * ∫ ω, X y ω ∂μ ≤ C

variable {μ : Measure Ω} [IsFiniteMeasure μ] {X : Site → Ω → ℝ} {B : ℝ}

namespace IsRapid

theorem integrable (h : IsRapid μ X B) (y : Site) : Integrable (X y) μ :=
  Integrable.of_bound (h.measurable y).aestronglyMeasurable B (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (h.nonneg y ω)]
    exact h.le y ω)

theorem memLp_term (h : IsRapid μ X B) (Q : ℕ) (p : ℝ≥0∞) (y : Site) :
    MemLp (fun ω => Twist.weight y ^ Q * X y ω) p μ :=
  (MemLp.of_bound (h.measurable y).aestronglyMeasurable B (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (h.nonneg y ω)]
    exact h.le y ω)).const_mul _

/-- The norms of the terms are summable. -/
theorem exists_eLpNorm_le (h : IsRapid μ X B) (Q : ℕ) {p : ℕ} (hp : p ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, eLpNorm (fun ω => Twist.weight y ^ Q * X y ω) p μ ≤
      ENNReal.ofReal (C * (Twist.weight y ^ 4)⁻¹) := by
  obtain ⟨C, hC⟩ := h.decay (Q * p + 4 * p)
  let D := max 1 (max B 1 ^ p * max C 0)
  have hD : 1 ≤ D := le_max_left _ _
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  refine ⟨D, hD0, fun y => ?_⟩
  have hw := weight_pos y
  have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have hb : 0 ≤ D * (Twist.weight y ^ 4)⁻¹ := mul_nonneg hD0 (inv_nonneg.mpr (pow_nonneg hw.le 4))
  rw [(h.memLp_term Q p y).eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hp)
    (ENNReal.natCast_ne_top p)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [ENNReal.toReal_natCast]
  have hterm (ω : Ω) : ‖Twist.weight y ^ Q * X y ω‖ ^ (p:ℝ) ≤
      Twist.weight y ^ (Q * p) * (max B 1 ^ p * X y ω) := by
    have hX := h.nonneg y ω
    have hB1 : 1 ≤ max B 1 := le_max_right _ _
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hw.le Q) hX), Real.rpow_natCast, mul_pow,
      ← pow_mul]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hw.le _)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
    rw [Nat.succ_eq_add_one, pow_succ]
    refine mul_le_mul_of_nonneg_right ?_ hX
    exact (pow_le_pow_left₀ hX ((h.le y ω).trans (le_max_left _ _)) n).trans
      (pow_le_pow_right₀ hB1 (Nat.le_succ n))
  have hint : ∫ ω, ‖Twist.weight y ^ Q * X y ω‖ ^ (p:ℝ) ∂μ ≤ (D * (Twist.weight y ^ 4)⁻¹) ^ p := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun ω => Real.rpow_nonneg (norm_nonneg _) _)
      (((h.integrable y).const_mul _).const_mul _) (ae_of_all _ hterm)).trans ?_
    rw [integral_const_mul, integral_const_mul, mul_pow, inv_pow, ← pow_mul]
    have h1 : Twist.weight y ^ (Q * p) * ∫ ω, X y ω ∂μ ≤ max C 0 * (Twist.weight y ^ (4 * p))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hw _)]
      refine (le_of_eq ?_).trans ((hC y).trans (le_max_left _ _))
      rw [pow_add]
      ring
    have h2 : max B 1 ^ p * max C 0 ≤ D ^ p :=
      (le_max_right _ _).trans (le_self_pow₀ hD hp)
    have h3 : 0 ≤ max B 1 ^ p := pow_nonneg (zero_le_one.trans (le_max_right _ _)) p
    calc
      _ = max B 1 ^ p * (Twist.weight y ^ (Q * p) * ∫ ω, X y ω ∂μ) := by ring
      _ ≤ max B 1 ^ p * (max C 0 * (Twist.weight y ^ (4 * p))⁻¹) := mul_le_mul_of_nonneg_left h1 h3
      _ = max B 1 ^ p * max C 0 * (Twist.weight y ^ (4 * p))⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (pow_nonneg hw.le _))
  refine (Real.rpow_le_rpow (integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _) hint
    (inv_nonneg.mpr hp0.le)).trans_eq ?_
  exact Real.pow_rpow_inv_natCast hb hp

theorem tsum_eLpNorm_ne_top (h : IsRapid μ X B) (Q : ℕ) {p : ℕ} (hp : p ≠ 0) :
    ∑' y, eLpNorm (fun ω => Twist.weight y ^ Q * X y ω) p μ ≠ ∞ := by
  obtain ⟨C, _, hC⟩ := h.exists_eLpNorm_le Q hp
  exact ((tsum_le_tsum hC).trans_lt
    (summable_inv_four.mul_left C).tsum_ofReal_lt_top).ne

/-- The weighted sum converges almost surely. -/
theorem ae_summable (h : IsRapid μ X B) (Q : ℕ) :
    ∀ᵐ ω ∂μ, Summable fun y => Twist.weight y ^ Q * X y ω := by
  have h1 := summable_norm_of_tsum_eLpNorm_ne_top (p := ((1:ℕ) : ℝ≥0∞)) (by simp)
    (h.tsum_eLpNorm_ne_top Q one_ne_zero)
  filter_upwards [h1] with ω hω
  exact hω.of_norm

/-- The weighted sum has all moments. -/
theorem memLp_tsum (h : IsRapid μ X B) (Q : ℕ) {p : ℕ} (hp : p ≠ 0) :
    MemLp (fun ω => ∑' y, Twist.weight y ^ Q * X y ω) p μ := by
  have hF : Fact ((1:ℝ≥0∞) ≤ p) := ⟨by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp⟩
  let f (y : Site) : Lp ℝ p μ := (h.memLp_term Q p y).toLp _
  have hf : ∑' y, ‖f y‖ₑ ≠ ∞ := by
    simp only [f, Lp.eNorm_toLp]
    exact h.tsum_eLpNorm_ne_top Q hp
  refine (Lp.memLp (∑' y, f y)).ae_eq ?_
  have hc : ∀ᵐ ω ∂μ, ∀ y, f y ω = Twist.weight y ^ Q * X y ω :=
    ae_all_iff.mpr fun y => (h.memLp_term Q p y).coeFn_toLp
  filter_upwards [Lp.coeFn_tsum hf, hc] with ω h1 h2
  rw [h1]
  exact tsum_congr h2

end IsRapid

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Sign
end
