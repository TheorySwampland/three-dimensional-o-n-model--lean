module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Ratio
import Mathlib.Tactic.Positivity

/-! Consequences of the local derivative bound for the full and retained
ratios. These include the density comparison near the lower endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open Set
local notation "U" => Set.Icc (0 : ℝ) 1

variable {R R' F F' ρ p : ℝ → ℝ} {B H L : ℝ} {K : ℕ}

def size (B : ℝ) (K : ℕ) (p ρ : ℝ → ℝ) (H : ℝ) : ℝ :=
  factor B K * (gap p ρ + H + Real.exp (-K))

theorem factor_ge (hB : 1 ≤ B) (K : ℕ) : B ≤ factor B K := by
  have h1 : B ≤ B^5 := le_self_pow₀ hB (by decide)
  exact h1.trans (le_trans (by
    exact le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hB) _) (by norm_num : (1:ℝ) ≤ 2097152))
    (le_mul_of_one_le_right (by have := zero_le_one.trans hB; positivity)
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg K)))))

theorem Cut.increment_le (h : Cut R R' F F' H) (hL : ∀ x ∈ U, |F' x| ≤ L) {r : ℝ}
    (hr : r ∈ U) : R r ≤ R 0 + L*r + H := by
  have h1 := h.low.diff_le hL (left_mem_Icc.mpr zero_le_one) hr
  rw [h.initial, sub_zero, abs_of_nonneg hr.1] at h1
  linarith only [(abs_le.mp h1).2, (h.diff_mem hr).2]

theorem Cut.spread (h : Cut R R' F F' H) (hL : ∀ x ∈ U, |F' x| ≤ L) :
    R 1 - R 0 ≤ L + H := by
  linarith only [h.increment_le hL (right_mem_Icc.mpr zero_le_one)]

namespace Ratio

theorem size_ge (h : Ratio B p ρ R) (hc : Cut R R' F F' (B*H)) (K : ℕ) :
    B*H ≤ size B K p ρ H := by
  have hh := nonneg_of_mul_nonneg_right hc.tail_nonneg h.pos
  exact mul_le_mul (factor_ge h.bound _) (by linarith only [h.gap_nonneg hc, Real.exp_pos (-(K:ℝ))])
    hh (h.pos.le.trans (factor_ge h.bound _))

theorem size_nonneg (h : Ratio B p ρ R) (hc : Cut R R' F F' (B*H)) (K : ℕ) :
    0 ≤ size B K p ρ H := hc.tail_nonneg.trans (h.size_ge hc _)

theorem spread (h : Ratio B p ρ R) (hc : Cut R R' F F' (B*H))
    (hp : QuotientBound (K+K) B (B * Real.exp (-K)) F F') :
    R 1 - R 0 ≤ 2 * size B K p ρ H := by
  refine (hc.spread (L := size B K p ρ H) (fun _ hx => h.derivative hc hp hx)).trans ?_
  linarith only [h.size_ge hc K]

theorem density_difference (h : Ratio B p ρ R) (hc : Cut R R' F F' (B*H))
    (hp : QuotientBound (K+K) B (B * Real.exp (-K)) F F') {x : ℝ} (hx : x ∈ U) :
    |p x - ρ x| ≤ 2 * B * size B K p ρ H := by
  have h1 := hc.mono (left_mem_Icc.mpr zero_le_one) hx hx.1
  have h2 := hc.mono hx (right_mem_Icc.mpr zero_le_one) hx.2
  have hu : |R x - 1| ≤ 2 * size B K p ρ H := by
    rw [abs_le]
    constructor <;> linarith only [h1, h2, (h.endpoints hc).1, (h.endpoints hc).2, h.spread hc hp]
  rw [h.eq _ hx, ← sub_one_mul, abs_mul, abs_of_pos (h.base_pos hx), mul_right_comm 2 B]
  exact mul_le_mul hu (h.upper _ hx) (h.base_pos hx).le ((abs_nonneg _).trans hu)

theorem density_upper (h : Ratio B p ρ R) (hc : Cut R R' F F' (B*H))
    (hp : QuotientBound (K+K) B (B * Real.exp (-K)) F F')
    {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) :
    p x ≤ B ^ 2 * (p y + size B K p ρ H * x + H) := by
  have h1 := hc.increment_le (L := size B K p ρ H) (fun _ hr => h.derivative hc hp hr) hx
  have h2 := hc.mono (left_mem_Icc.mpr zero_le_one) hy hy.1
  have h3 : R y ≤ B * p y := by
    rw [h.eq _ hy, mul_left_comm]
    exact le_mul_of_one_le_right (hc.pos _ hy).le (h.lower y hy)
  have h4 := le_mul_of_one_le_left (mul_nonneg (h.size_nonneg hc K) hx.1) h.bound
  rw [h.eq _ hx, sq B, mul_assoc B B, mul_comm (R x)]
  exact mul_le_mul (h.upper x hx) (by linarith only [h1, h2, h3, h4]) (hc.pos _ hx).le h.pos.le

end Ratio

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
