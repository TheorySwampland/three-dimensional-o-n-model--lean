module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! The price of the two changes of sign boundary conditions is paid
by the number of selected disjoint tests. The remaining error is uniform
in the number of boundary contacts. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Price

open Filter

private theorem size {n r : ℕ} (hn : 27 ≤ n) (hr : r ≤ n^8) :
    ((box (r-n)).card : ℝ) ≤ (n:ℝ)^25 := by
  suffices (box (r-n)).card ≤ n^25 by exact_mod_cast this
  rw [PhaseDiagram.Pressure.box_card]
  have hp : 1 ≤ n^8 := one_le_pow₀ (by omega)
  calc
    _ ≤ (3 * n^8)^3 := Nat.pow_le_pow_left (by omega) _
    _ = 27 * n^24 := by ring
    _ ≤ n * n^24 := Nat.mul_le_mul_right _ hn
    _ = n^25 := by ring

private theorem tail {x y t : ℝ} (hx : 27 ≤ x) (hy : 0 ≤ y) (hcard : y ≤ x^25)
    (k : ℕ) (hk : t + t ≤ (k:ℝ)+1) :
    y * Real.exp t * (y^(k+1) * (1/x^100)^(k+1)) * Real.exp t ≤ 1/x^2 := by
  have hx' : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hE : Real.exp (t+t) ≤ Real.exp 1 ^ (k+1) := by
    rw [← Real.exp_natCast_mul, Real.exp_le_exp, Nat.cast_add_one, mul_one]
    exact hk
  have hq : y * (1/x^100) * Real.exp 1 ≤ x^26 / x^100 := by
    rw [mul_one_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact (mul_le_mul hcard (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ x)
      (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  have hq' : x^26 / x^100 ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ hx' (by norm_num)
  calc
    _ = y * (y^(k+1) * (1/x^100)^(k+1)) * Real.exp (t+t) := by
      rw [Real.exp_add]
      ring
    _ ≤ y * (y^(k+1) * (1/x^100)^(k+1)) * Real.exp 1 ^ (k+1) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = y * (y * (1/x^100) * Real.exp 1)^(k+1) := by rw [mul_pow, mul_pow, mul_assoc]
    _ ≤ x^25 * (x^26 / x^100) :=
      mul_le_mul hcard ((pow_le_of_le_one (by positivity) (hq.trans hq')
        (Nat.succ_ne_zero k)).trans hq) (by positivity) (by positivity)
    _ ≤ 1/x^2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ hx' (by norm_num)

theorem bound {β : ℝ} (hβ : 0 ≤ β) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ n^8 → ∀ B : ℕ, ∃ k : ℕ,
      (((box (2*n)).card * k : ℕ) : ℝ) +
        ((box (r-n)).card : ℝ) * Real.exp (12*β*B) *
          (((box (r-n)).card : ℝ)^(k+1) * (1/(n:ℝ)^100)^(k+1)) * Real.exp (12*β*B) ≤
        ((box (2*n)).card : ℝ)*24*β*B + 1/(n:ℝ)^2 := by
  filter_upwards [eventually_ge_atTop 27] with n hn r hr B
  let k := ⌊24 * β * B⌋₊
  refine ⟨k, add_le_add ?_ (tail (by exact_mod_cast hn) (Nat.cast_nonneg _)
    (size hn hr) k ?_)⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ 24 * β * B))
      (Nat.cast_nonneg _)).trans_eq (by ring)
  · rw [show 12 * β * B + 12 * β * B = 24 * β * B by ring]
    exact (Nat.lt_floor_add_one _).le

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Price
