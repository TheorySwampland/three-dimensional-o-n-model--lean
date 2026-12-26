module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Count.Product

/-! Two scalar exponential tangents give the count entropy estimate with a single pressure cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Count

open Finset PhaseDiagram
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {m : ℕ}
  {k : Side E → ℝ} {c : Chain.Step E m → ℝ} {B L K : ℝ}

theorem tangent {x y z a b : ℝ} (h : Real.exp y ≤ z) :
    Real.exp x * (y + (2 - (a + b))) ≤
      Real.exp (2 * x) / Real.exp a + z / Real.exp b := by
  have ha := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - a)) (Real.exp_pos x).le
  have hb := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y - x - b)) (Real.exp_pos x).le
  rw [← Real.exp_add, show x + (x - a) = 2 * x - a by ring, Real.exp_sub] at ha
  rw [← Real.exp_add, show x + (y - x - b) = y - b by ring, Real.exp_sub] at hb
  linarith only [ha, hb, div_le_div_of_nonneg_right h (Real.exp_pos b).le]

omit [Fintype V] in
theorem offset_double (t : E → ℝ) (n : Flow (Side E)) :
    Chain.offset (fun e => 2 * t e) n = 2 * Chain.offset t n := by
  rw [Chain.offset, Chain.offset, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem tilt_double (u v : E → V) (hk : 0 ≤ k) (hc : 0 ≤ c)
    (t : E → ℝ) (n : Flow (Side E)) :
    Chain.law u v k c 0 n * (Real.exp (2 * Chain.offset t n) /
        Real.exp (Chain.gain u v k c (fun e => 2 * t e))) =
      Chain.law u v k c (fun e => 2 * t e) n := by
  rw [Chain.gain, Real.exp_log (Chain.ratio_pos u v hk hc _), ← offset_double,
    ← mul_div_assoc, ← Chain.law_tilt u v hk hc,
    mul_div_cancel_left₀ _ (Chain.ratio_pos u v hk hc _).ne']

theorem point (u v : E → V) (hk : 0 ≤ k) (hc : 0 ≤ c)
    (t : E → ℝ) (hL : 0 < L) (B : ℝ) (n : Flow (Side E)) :
    Chain.ratio u v k c t * (Chain.law u v k c t n *
      (L / 2 * high B n + (2 - (Chain.gain u v k c (fun e => 2 * t e) + loss E B L)))) ≤
      Chain.law u v k c (fun e => 2 * t e) n +
      Chain.law u v k c 0 n * test B L n / Real.exp (loss E B L) := by
  have h := tangent (x := Chain.offset t n) (a := Chain.gain u v k c (fun e => 2 * t e))
    (b := loss E B L) (high_le hL B n)
  rw [← mul_assoc, Chain.law_tilt u v hk hc, mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (Chain.law_nonneg u v hk hc 0 n)).trans_eq ?_
  rw [mul_add, tilt_double u v hk hc, ← mul_div_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Count
end
