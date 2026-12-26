module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Zero.Tail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! For reciprocal arguments at least half the linear coefficient,
the cubic term cancels at most two thirds of the quadratic one.
All later terms lie between the two alternating truncations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Zero

theorem bound {d : ℕ → ℝ} {B : ℝ} (hB : 0 < B) (hn : ∀ k, 0 ≤ d k)
    (h0 : d 0 = 1) (h1 : d 1 = B)
    (hstep : ∀ k : ℕ, ((k:ℝ)+1) * d (k+1) ≤ B * d k)
    {u s : ℝ} (hu : B/2 ≤ u) (hs : HasSum (fun k => (-1:ℝ)^k * (d k / u^k)) s) :
    1 - B/u + d 2 / (3*u^2) ≤ s ∧ s ≤ 1 - B/u + d 2 / u^2 := by
  have hp := (half_pos hB).trans_le hu
  have hr (k : ℕ) : ((k:ℝ)+1) * (d (k+1) / u^(k+1)) ≤ 2 * (d k / u^k) := by
    have h := (hstep k).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hu] : B ≤ 2*u) (hn k))
    rw [← mul_div_assoc]
    refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
    rw [pow_succ]
    field_simp
  have ha : Antitone (fun k : ℕ => d (k+2) / u^(k+2)) := by
    refine antitone_nat_of_succ_le fun k => ?_
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
    refine le_trans ?_ (hr (k+2))
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (hn _) (by positivity))
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨hl,hh⟩ := tail (a := fun k => d k / u^k) ha hs
  rw [h0, h1, pow_zero, div_one, pow_one] at hl hh
  have h3 := hr 2
  norm_num at h3
  rw [mul_comm 3, ← div_div]
  constructor <;> linarith only [hl,hh,h3]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Zero
