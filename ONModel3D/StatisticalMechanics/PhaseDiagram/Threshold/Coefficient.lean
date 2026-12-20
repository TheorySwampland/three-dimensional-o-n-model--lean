module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Coefficients of the radial partition function in continuity/star.md,
lines 3–28. The index n is the number of spin coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open Filter
open scoped Topology

variable {n : ℕ}

def rise (n k : ℕ) : ℝ := ∏ a ∈ Finset.range k, ((n:ℝ)+2*a)

def coeff (n k : ℕ) : ℝ := 1 / (2^k * (k.factorial:ℝ) * rise n k)

theorem rise_one (hn : 0 < n) (k : ℕ) : 1 ≤ rise n k :=
  Finset.one_le_prod₀ fun a _ => (show 1 ≤ (n:ℝ) by exact_mod_cast hn).trans
    (le_add_of_nonneg_right (by positivity))

theorem rise_pos (hn : 0 < n) (k : ℕ) : 0 < rise n k :=
  zero_lt_one.trans_le (rise_one hn k)

theorem coeff_zero (n : ℕ) : coeff n 0 = 1 := by simp [coeff,rise]

theorem coeff_pos (hn : 0 < n) (k : ℕ) : 0 < coeff n k :=
  div_pos zero_lt_one (mul_pos (mul_pos (by positivity)
    (Nat.cast_pos.mpr (Nat.factorial_pos _))) (rise_pos hn k))

theorem coeff_le (hn : 0 < n) (k : ℕ) : coeff n k ≤ 1 / (k.factorial:ℝ) := by
  have hk : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact one_div_le_one_div_of_le hk
    ((le_mul_of_one_le_left hk.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans
      (le_mul_of_one_le_right (by positivity) (rise_one hn k)))

theorem rise_succ (n k : ℕ) : rise n (k+1) = rise n k * (n + 2*(k:ℝ)) :=
  Finset.prod_range_succ _ k

theorem rise_forward (n k : ℕ) : rise n (k+1) = rise (n+2) k * n := by
  rw [rise,Finset.prod_range_succ',rise]
  simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_zero,mul_zero,add_zero,Nat.cast_one]
  congr 1
  exact Finset.prod_congr rfl fun _ _ => by ring

theorem coeff_succ (n k : ℕ) :
    coeff n (k+1) = coeff n k / (2*(k+1)*(n+2*(k:ℝ))) := by
  rw [coeff,coeff,rise_succ,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,div_div]
  ring

theorem coeff_shift (n : ℕ) (k : ℕ) :
    coeff (n+2) k / (n:ℝ) = coeff n k / (n+2*(k:ℝ)) := by
  have h := (rise_forward n k).symm.trans (rise_succ n k)
  rw [coeff,coeff,div_div,div_div,mul_assoc (_ * _),h]
  rw [mul_assoc (_ * _)]

def part (n : ℕ) (t : ℝ) := ∑' k : ℕ, coeff n k * t^k

def gain (n : ℕ) (t : ℝ) := part (n+2) t / (n * part n t)

theorem coeff_summable (hn : 0 < n) (t : ℝ) :
    Summable fun k : ℕ => coeff n k * t^k := by
  refine .of_norm_bounded (Real.summable_pow_div_factorial |t|) ?_
  intro k
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (coeff_pos hn _)]
  exact (mul_le_mul_of_nonneg_right (coeff_le hn k) (by positivity : 0 ≤ |t| ^ k)).trans_eq
    (by ring)

theorem part_pos (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) : 0 < part n t := by
  refine (coeff_summable hn t).tsum_pos (fun k => mul_nonneg (coeff_pos hn k).le
    (pow_nonneg ht _)) 0 ?_
  rw [coeff_zero,pow_zero,one_mul]
  exact zero_lt_one

theorem gain_pos (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) : 0 < gain n t :=
  div_pos (part_pos (by omega) ht) (mul_pos (Nat.cast_pos.mpr hn) (part_pos hn ht))

theorem gain_zero (n : ℕ) : gain n 0 = 1 / (n:ℝ) := by
  have h (k : ℕ) : part k 0 = 1 := by
    rw [part,tsum_eq_single 0,coeff_zero,pow_zero,one_mul]
    exact fun j hj => by rw [zero_pow hj,mul_zero]
  rw [gain,h,h,mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
