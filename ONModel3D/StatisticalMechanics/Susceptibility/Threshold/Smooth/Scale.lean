module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth.Difference
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth.Dyadic
import Mathlib.Data.Nat.Log

/-! Dyadic lengths that fit inside the common translation range.
The largest length is comparable to the wall radius, with a factor
depending only on the desired order and moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth

variable {p k d n j m : ℕ} {B : ℝ}

def width (p k : ℕ) := 8 * ((order p k + 1) * (k + 1))

theorem width_pos (p k : ℕ) : 1 ≤ width p k := by
  unfold width
  exact Nat.succ_le_of_lt (by positivity)

def factor (p k : ℕ) : ℝ :=
  (k:ℝ)^(order p k) + 3^(order p k) * (4 * (width p k : ℝ))^k

theorem factor_pos (p k : ℕ) : 0 < factor p k := by
  have h := width_pos p k
  unfold factor
  positivity

theorem select (hn : width p k ≤ n) :
    ∃ m : ℕ, width p k * 2^m ≤ n ∧ n ≤ 2 * width p k * 2^m := by
  let w := width p k
  have hw : 0 < w := width_pos p k
  let m := Nat.log 2 (n/w)
  have hl : 2^m ≤ n/w := Nat.pow_log_le_self 2 (Nat.div_pos hn hw).ne'
  have hu : n/w < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n/w)
  refine ⟨m, (Nat.le_div_iff_mul_le hw).mp hl |>.trans_eq' (Nat.mul_comm ..), ?_⟩
  refine (Nat.div_lt_iff_lt_mul hw |>.mp hu).le.trans_eq ?_
  rw [pow_succ]
  unfold w
  ring

theorem fit (hd : d ≤ k) (hj : j ≤ m) (hm : width p k * 2^m ≤ n) :
    0 + (order p k + 1) * (2^j * d) ≤ n / 8 := by
  rw [zero_add, Nat.le_div_iff_mul_le (by decide : 0 < 8)]
  refine le_trans ?_ hm
  calc
    _ ≤ (order p k + 1) * (2^m * (k+1)) * 8 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide : 0 < 2) hj) (Nat.le_succ_of_le hd)))
    _ = width p k * 2^m := by unfold width; ring

theorem scale_low (hd : d ≤ k) (hm : width p k * 2^m ≤ n) (hB : 0 ≤ B) (j : ℕ) :
    ((d:ℝ) * ((2^j : ℕ):ℝ))^order p k * (B / (n:ℝ)^(order p k + d)) ≤
      factor p k * (B / (n:ℝ)^d) * ((2:ℝ)^j/2^m)^order p k := by
  have hmn : (2:ℝ)^m ≤ n := by
    exact_mod_cast (Nat.le_mul_of_pos_left (2^m) (width_pos p k)).trans hm
  have hn : 0 < (n:ℝ) := (by positivity : 0 < (2:ℝ)^m).trans_le hmn
  have hc : (d:ℝ)^(order p k) ≤ factor p k :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hd) _).trans
      (le_add_of_nonneg_right (by positivity))
  push_cast
  calc
    _ = (d:ℝ)^(order p k) * (B / (n:ℝ)^d) * ((2:ℝ)^j/n)^order p k := by
      rw [pow_add (n:ℝ), mul_pow, div_pow]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity))
      (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hmn) _) (by positivity)
      (mul_nonneg (factor_pos ..).le (by positivity))

theorem scale_high (hd : d ≤ k) (hj : j ≤ m) (hn : 0 < n)
    (hm : n ≤ 2 * width p k * 2^m) (hB : 0 ≤ B) :
    (3:ℝ)^order p k * ((2 / ((2^j:ℕ):ℝ))^d * B) ≤
      factor p k * (B / (n:ℝ)^d) * ((2:ℝ)^m/2^j)^k := by
  have hv : 1 ≤ (width p k:ℝ) := by exact_mod_cast width_pos p k
  have ht : 1 ≤ (2:ℝ)^m/2^j :=
    (one_le_div (by positivity)).mpr (pow_le_pow_right₀ one_le_two hj)
  have hq : (2:ℝ)*n/2^j ≤ 4 * (width p k:ℝ) * ((2:ℝ)^m/2^j) := by
    have hb : (n:ℝ) ≤ 2 * width p k * (2:ℝ)^m := by exact_mod_cast hm
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb zero_le_two)
      (by positivity : 0 ≤ (2:ℝ)^j)).trans_eq ?_
    ring
  have hc : (3:ℝ)^order p k * (4 * (width p k:ℝ))^k ≤ factor p k :=
    le_add_of_nonneg_left (by positivity)
  have ha : (2*(n:ℝ)/2^j)^d ≤ (4 * (width p k:ℝ))^k * ((2:ℝ)^m/2^j)^k := by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hq d).trans (pow_le_pow_right₀
      (one_le_mul_of_one_le_of_one_le (by linarith only [hv]) ht) hd)
  push_cast
  calc
    _ = (3:ℝ)^order p k * (B/n^d) * (2*(n:ℝ)/2^j)^d := by
      rw [div_pow, div_pow, mul_pow]
      field_simp
    _ ≤ (3:ℝ)^order p k * (B/n^d) *
          ((4 * (width p k:ℝ))^k * ((2:ℝ)^m/2^j)^k) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    _ = (3:ℝ)^order p k * (4 * (width p k:ℝ))^k * (B/n^d) * ((2:ℝ)^m/2^j)^k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
      (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth
end
