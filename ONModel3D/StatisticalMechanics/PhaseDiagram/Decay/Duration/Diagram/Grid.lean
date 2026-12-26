module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Interpolate
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The one-variable estimate in nullcone/diagram.md (5)-(6). Use finite uniform grids
and a lower cutoff in the geometric mean. The exceptional grid point nearest the zero of
an affine function costs at most one factor of the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Finset

variable {m : ℕ}

/-- The lower cutoff on the grid of mesh `1/m`. -/
def cutoff (m : ℕ) (x : ℝ) := max ((1 / 2 : ℝ) ^ m) (min 1 x)

theorem cutoff_nonneg (m : ℕ) (x : ℝ) : 0 ≤ cutoff m x :=
  (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m).trans (le_max_left _ _)

theorem cutoff_le (m : ℕ) (x : ℝ) : cutoff m x ≤ 1 :=
  max_le (pow_le_one₀ (by norm_num) (by norm_num)) (min_le_left _ _)

/-- A common lower bound for the geometric means of cutoff absolute values. -/
def rate : ℝ := 1 / (8 * Real.exp 1)

theorem rate_pos : 0 < rate := by unfold rate; positivity

theorem rate_le : rate ≤ 1 := by
  unfold rate
  rw [div_le_iff₀ (by positivity)]
  linarith [Real.add_one_le_exp 1]

theorem grid_cost {j : ℕ} (hm : 0 < m) (hj : j ≤ m) :
    rate ^ (m + 1) ≤ (1 / 2 : ℝ) ^ m *
      ((j.factorial : ℝ) * (m - j).factorial / (2 * m) ^ m) := by
  have h1 : (m.factorial : ℝ) ≤ 2 ^ m * (j.factorial * ((m - j).factorial : ℝ)) := by
    rw [← Nat.choose_mul_factorial_mul_factorial hj]
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_two_pow m j)
      (by positivity)
  have h2 := (div_le_iff₀ (by positivity)).mp (factorial_cost m)
  have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  refine (pow_le_pow_of_le_one rate_pos.le rate_le (Nat.le_succ _)).trans ?_
  have hm' : 0 < (m : ℝ) := by positivity
  unfold rate
  rw [div_pow, div_pow, one_pow, mul_pow, mul_pow]
  field_simp
  rw [show (8 : ℝ) = 2 * 2 * 2 by norm_num, mul_pow, mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ((2 : ℝ) ^ m) ^ 2)]

theorem grid_distance (j : Fin (m + 1)) :
    ∏ k ∈ univ.erase j, |(j.val : ℝ) - (k.val : ℝ)| =
      (j.val.factorial : ℝ) * (m - j.val).factorial := by
  rw [← prod_distance (Nat.le_of_lt_succ j.isLt)]
  refine prod_bij (fun k _ => k.val) (fun k hk => mem_erase.mpr ⟨fun h =>
    ne_of_mem_erase hk (Fin.ext h), mem_range.mpr k.isLt⟩)
    (fun _ _ _ _ h => Fin.ext h) (fun k hk => ?_) (fun _ _ => rfl)
  refine ⟨⟨k, mem_range.mp (mem_of_mem_erase hk)⟩, mem_erase.mpr ⟨?_, mem_univ _⟩, rfl⟩
  exact fun h => ne_of_mem_erase hk (congrArg Fin.val h)

/-- Varying one random coordinate gives the pair separation in `hg`, by the triangle
inequality and the lower bound on the magnitude of the slope. -/
theorem grid (hm : 0 < m) (g : Fin (m + 1) → ℝ)
    (hg : ∀ j k, |(j.val : ℝ) - k.val| ≤ m * (g j + g k)) :
    rate ^ (m + 1) ≤ ∏ j, cutoff m (g j) := by
  obtain ⟨j, hj⟩ := Finite.exists_min g
  rw [← mul_prod_erase _ _ (mem_univ j)]
  have hm' : 0 < (m : ℝ) := by positivity
  refine (grid_cost hm (Nat.le_of_lt_succ j.isLt)).trans
    (mul_le_mul (le_max_left _ _) ?_ (by positivity) (cutoff_nonneg _ _))
  have hcard : (univ.erase j).card = m := by simp
  rw [← grid_distance j]
  calc _ = ∏ k ∈ univ.erase j, |(j.val : ℝ) - k.val| / (2 * m) := by
           rw [prod_div_distrib, prod_const, hcard]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) fun k _ => by
      refine le_trans ?_ (le_max_right _ _)
      rw [le_min_iff, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
      constructor
      · have h1 : (j.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ j.isLt
        have h2 : (k.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ k.isLt
        rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j.val, Nat.cast_nonneg (α := ℝ) k.val]
      · nlinarith [hg j k, mul_le_mul_of_nonneg_left (hj k) hm'.le]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
