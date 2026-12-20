module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Coefficient
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-! The coefficients after translating the radial expansion,
continuity/star.md, lines 24–28. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

theorem rise_add (n j k : ℕ) : rise n (j+k) = rise n j * rise (n+2*j) k := by
  unfold rise
  rw [Finset.prod_range_add]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun a _ => ?_)
  push_cast
  ring

theorem coeff_add (n j k : ℕ) :
    coeff n (j+k) * ((j+k).choose j : ℝ) = coeff n j * coeff (n+2*j) k := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j k)
  rw [Nat.add_sub_cancel_left] at h
  have hp : 0 < ((j+k).choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right j k))
  have hd : (2:ℝ)^(j+k) * ((j+k).factorial : ℝ) * rise n (j+k) =
      ((j+k).choose j : ℝ) *
        ((2^j * (j.factorial : ℝ) * rise n j) * (2^k * (k.factorial : ℝ) * rise (n+2*j) k)) := by
    rw [rise_add, pow_add, ← h, Nat.cast_mul, Nat.cast_mul]
    ac_rfl
  unfold coeff
  rw [hd, one_div, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hp.ne', mul_one,
    mul_inv_rev, one_div, one_div, mul_comm]

theorem sum_diagonal {n : ℕ} (_hn : 0 < n) (t u : ℝ) (m : ℕ) :
    (∑ p ∈ Finset.antidiagonal m, coeff n p.1 * u^p.1 *
      (coeff (n+2*p.1) p.2 * t^p.2)) = coeff n m * (t+u)^m := by
  rw [add_comm t u, (Commute.all u t).add_pow', Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨j,k⟩ hjk
  have he : j + k = m := Finset.mem_antidiagonal.mp hjk
  subst m
  dsimp only
  rw [nsmul_eq_mul, ← mul_assoc (coeff n (j+k)), coeff_add]
  ac_rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
