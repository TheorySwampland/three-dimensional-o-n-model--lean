module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A radial run is the sum of the actual endpoint prices, one per
doubling. After summation the first moments join up exactly and the
contracting part leaves only one final boundary term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

def run (S : Finset Sweep.Site → ℝ) (r : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, price S (r * 2^i)

variable {S : Finset Sweep.Site → ℝ} {M K r B : ℝ}

theorem run_zero (S : Finset Sweep.Site → ℝ) (r : ℝ) : run S r 0 = 0 := by simp [run]

theorem run_succ (S : Finset Sweep.Site → ℝ) (r : ℝ) (n : ℕ) :
    run S r (n+1) = run S r n + price S (r*2^n) := Finset.sum_range_succ ..

theorem run_nonneg (hs : StripEntropy S M) (he : ExteriorDecay S) (hr : 0 < r) (n : ℕ) :
    0 ≤ run S r n :=
  Finset.sum_nonneg fun _ _ => price_nonneg hs he (by positivity)

theorem run_add (S : Finset Sweep.Site → ℝ) (r : ℝ) (n m : ℕ) :
    run S r (n+m) = run S r n + run S (r*2^n) m := by
  simp only [run, Finset.sum_range_add, pow_add, ← mul_assoc]

theorem run_bound (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (hr : 0 < r) (n : ℕ) :
    run S r n ≤ n * (8193 * budget S (r*2^n)) := by
  have h (i : ℕ) (hi : i ∈ Finset.range n) : price S (r*2^i) ≤ 8193 * budget S (r*2^n) :=
    (price_le hs he hk hh (by positivity)).trans
      (mul_le_mul_of_nonneg_left (budget_mono hs he hk hh (mul_pos hr (by positivity))
        (mul_pos hr (by positivity))
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (Finset.mem_range.mp hi).le)
          hr.le)) (by norm_num))
  simpa only [run, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum h

theorem run_price (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (hr : 0 < r) (n : ℕ)
    (hx : ∀ x ∈ Ioc 0 (r*2^n), excess S x (8*x) ≤ B) :
    run S r n ≤ 3 * price S (r*2^n) + n * (400*M + 600*B) +
      40000 * radial S (r/30) (r*2^n/30) angle := by
  induction n with
  | zero =>
    rw [run_zero, pow_zero, mul_one, Nat.cast_zero, zero_mul, radial,
      intervalIntegral.integral_same, mul_zero, add_zero, add_zero]
    exact mul_nonneg (by norm_num) (price_nonneg hs he hr)
  | succ n ih =>
    have ht : 0 < r*2^n := by positivity
    have hu : r * 2^(n+1) = 2 * (r * 2^n) := by rw [pow_succ]; ring
    have hl : r * 2^n ≤ r * 2^(n+1) := by rw [hu]; linarith only [ht]
    have hi := ih fun x h => hx x ⟨h.1,h.2.trans hl⟩
    have h₁ := price_next hs hf he hk hh ht
    have h₂ := hx (r*2^n/10) ⟨by positivity, (div_le_self ht.le (by norm_num)).trans hl⟩
    have ha : r/30 ≤ r*2^n/30 :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_right hr.le (one_le_pow₀ one_le_two)) (by norm_num)
    have hb := div_le_div_of_nonneg_right hl (show 0 ≤ (30:ℝ) by norm_num)
    rw [run_succ, Nat.cast_succ, radial, ← intervalIntegral.integral_add_adjacent_intervals
      (integrable_radial hs angle (by positivity) ha)
      (integrable_radial hs angle (by positivity) hb), hu]
    unfold radial at hi h₁
    linarith only [hi,h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
end
