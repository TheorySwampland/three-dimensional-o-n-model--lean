module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Modified Bessel coefficients of integer order. At a fixed net current
of absolute value j, n is the number of extra pairs of opposite arrows.
The argument d is the undivided strength of the edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel

def term (d : ℝ) (j n : ℕ) : ℝ :=
  (d / 2) ^ (j + n) / (j + n).factorial * ((d / 2) ^ n / n.factorial)

def I (d : ℝ) (j : ℕ) : ℝ := ∑' n, term d j n

/-- The conditional mean of the total multiplicity. -/
def psi (d : ℝ) (j : ℕ) : ℝ := (j : ℝ) + d * I d (j + 1) / I d j

/-- Coefficients after removing the factor (d/2)^j and setting r = (d/2)^2. -/
def seriesTerm (j n : ℕ) (r : ℝ) : ℝ :=
  r ^ n / n.factorial / (j + n).factorial

def series (j : ℕ) (r : ℝ) : ℝ := ∑' n, seriesTerm j n r

variable {d : ℝ}

theorem term_eq (d : ℝ) (j n : ℕ) :
    term d j n = (d / 2) ^ j * seriesTerm j n ((d / 2) ^ 2) := by
  rw [term, seriesTerm, pow_add, ← pow_mul, Nat.mul_comm 2 n, pow_mul]
  ring

theorem seriesTerm_le {r R : ℝ} (h : |r| ≤ R) (j n : ℕ) :
    ‖seriesTerm j n r‖ ≤ R ^ n / n.factorial := by
  rw [Real.norm_eq_abs, seriesTerm, abs_div, abs_div, abs_pow, Nat.abs_cast, Nat.abs_cast]
  exact (div_le_self (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos _))).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h _) (Nat.cast_nonneg _))

theorem hasSum_series (j : ℕ) (r : ℝ) :
    HasSum (fun n => seriesTerm j n r) (series j r) := by
  exact (Summable.of_norm_bounded (Real.summable_pow_div_factorial |r|)
    (fun n => seriesTerm_le le_rfl j n)).hasSum

theorem summable_term (d : ℝ) (j : ℕ) : Summable (term d j) :=
  ((hasSum_series j ((d / 2) ^ 2)).mul_left ((d / 2) ^ j)).summable.congr
    (fun n => (term_eq d j n).symm)

theorem hasSum_I (d : ℝ) (j : ℕ) : HasSum (term d j) (I d j) :=
  (summable_term d j).hasSum

theorem I_eq (d : ℝ) (j : ℕ) : I d j = (d / 2) ^ j * series j ((d / 2) ^ 2) :=
  (hasSum_I d j).unique (((hasSum_series j ((d / 2) ^ 2)).mul_left _).congr_fun (term_eq d j))

@[simp] theorem I_zero_succ (j : ℕ) : I 0 (j + 1) = 0 := by
  simp [I_eq]

@[simp] theorem I_zero_zero : I 0 0 = 1 := by
  rw [I, tsum_eq_single 0]
  · simp [term]
  · intro n hn
    simp [term, zero_pow hn]

theorem term_nonneg (hd : 0 ≤ d) (j n : ℕ) : 0 ≤ term d j n := by
  unfold term
  positivity

theorem term_pos (hd : 0 < d) (j n : ℕ) : 0 < term d j n := by
  have hn : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
  have hjn : (0 : ℝ) < (j + n).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  unfold term
  positivity

theorem I_nonneg (hd : 0 ≤ d) (j : ℕ) : 0 ≤ I d j := tsum_nonneg (term_nonneg hd j)

theorem I_pos (hd : 0 < d) (j : ℕ) : 0 < I d j :=
  (summable_term d j).tsum_pos (term_nonneg hd.le j) 0 (term_pos hd j 0)

theorem psi_ge (hd : 0 < d) (j : ℕ) : (j : ℝ) ≤ psi d j :=
  le_add_of_nonneg_right (div_nonneg (mul_nonneg hd.le (I_nonneg hd.le _)) (I_nonneg hd.le _))

theorem psi_nonneg (hd : 0 < d) (j : ℕ) : 0 ≤ psi d j :=
  (Nat.cast_nonneg _).trans (psi_ge hd j)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel
end
