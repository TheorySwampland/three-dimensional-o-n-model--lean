module

public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Lattice
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For a nonempty mode, split one exponential between the lattice
label and the occupation number. The polynomial factor is summable
against the remaining scalar geometric sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy

open Real Finset

variable (N : ℕ) {r : ℝ}

def weight (N : ℕ) (r : ℝ) (k : Mode) (n : ℕ) :=
  (1 + (n:ℝ)) ^ N * Real.exp ((-r * (2*π)) * (length k * n))

def series (N : ℕ) (r : ℝ) (n : ℕ) :=
  (2:ℝ)^N * ((n:ℝ)^N * Real.exp (-(r*π)) ^ n)

def excess (N : ℕ) (r : ℝ) (k : Mode) :=
  Real.exp (-(r*π * length k)) * ∑' n, series N r n

theorem weight_nonneg (r : ℝ) (k : Mode) (n : ℕ) : 0 ≤ weight N r k n := by
  unfold weight
  positivity

theorem weight_zero (r : ℝ) (k : Mode) : weight N r k 0 = 1 := by simp [weight]

theorem envelope_nonneg (a : Occupation) : 0 ≤ envelope N a :=
  prod_nonneg fun _ _ => by positivity

theorem weight_prod (r : ℝ) (a : Occupation) :
    a.prod (weight N r) = envelope N a * Real.exp (-r * frequency a) := by
  simp only [Finsupp.prod, weight, prod_mul_distrib, ← Real.exp_sum, ← mul_sum,
    envelope, frequency_eq, mul_assoc]

theorem series_nonneg (r : ℝ) (n : ℕ) : 0 ≤ series N r n := by
  unfold series
  positivity

theorem series_summable (hr : 0 < r) : Summable (series N r) := by
  have hu : ‖Real.exp (-(r*π))‖ < 1 := by
    rw [norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    exact neg_neg_of_pos (by positivity)
  exact (summable_pow_mul_geometric_of_norm_lt_one N hu).mul_left (2^N)

theorem excess_nonneg (r : ℝ) (k : Mode) : 0 ≤ excess N r k :=
  mul_nonneg (Real.exp_pos _).le (tsum_nonneg (series_nonneg N r))

theorem excess_summable (hr : 0 < r) : Summable (excess N r) :=
  (summable_modes (mul_pos hr pi_pos)).mul_right _

theorem weight_le (hr : 0 < r) (k : Mode) {n : ℕ} (hn : n ≠ 0) :
    weight N r k n ≤ Real.exp (-(r*π * length k)) * series N r n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have he : -r * (2*π) * (length k * n) ≤ -(r*π * length k) + (-(r*π)) * n := by
    have hx := mul_le_mul_of_nonneg_left hn' (length_nonneg k)
    have hy := mul_le_mul_of_nonneg_right (length_ge k) (Nat.cast_nonneg n)
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hx hy) (mul_pos hr pi_pos).le]
  have hu := pow_le_pow_left₀ (by positivity) (by linarith : 1 + (n:ℝ) ≤ 2 * n) N
  refine (mul_le_mul hu (Real.exp_le_exp.mpr he) (Real.exp_pos _).le
    (by positivity)).trans_eq ?_
  rw [Real.exp_add, Real.exp_mul_natCast, mul_pow, series]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy
end
