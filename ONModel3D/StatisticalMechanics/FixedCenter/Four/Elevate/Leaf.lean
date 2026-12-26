module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate.Parameter
import Mathlib.Tactic

/-! Control of the leaf displacement in the radial Gaussian factor.
If the original radius is below the inverse cutoff, the cutoff
itself gives a lower bound on the variance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate

open MeasureTheory Finset
open Four.Normal (radial)
open scoped ENNReal

open Four.Stream (Graph Profile Positive Center Branch)

variable {N : ℕ+} {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {X : Finset V} {Y : Finset E} {s L : ℝ} {p : Profile N V E}

variable {r : ℝ}

theorem leaf_add (s : ℝ) (hL : 4 ≤ L) (r : ℝ) :
    r + s / L ≤ leaf (s / L) L⁻¹ r := by
  unfold leaf
  split_ifs
  · exact le_add_of_nonneg_right (inv_cutoff hL).1.le
  exact le_add_of_nonneg_right le_rfl

theorem leaf_le (hs : 0 < s) (hL : 4 ≤ L) (r : ℝ) :
    r ≤ leaf (s / L) L⁻¹ r :=
  (le_add_of_nonneg_right (div_nonneg hs.le (cutoff_pos hL).le)).trans (leaf_add s hL r)

theorem leaf_floor (hs : 0 < s) (hL : 4 ≤ L) (hr : 0 < r) :
    L⁻¹ ≤ leaf (s / L) L⁻¹ r := by
  by_cases hl : r < L⁻¹
  · rw [leaf, ite_eq_left hl]
    exact le_add_of_nonneg_left (add_nonneg hr.le (div_nonneg hs.le (cutoff_pos hL).le))
  exact (not_lt.mp hl).trans (leaf_le hs hL r)

theorem leaf_cost (hs : 0 < s) (hs' : s ≤ 1) (hL : 4 ≤ L) (hr : 0 < r)
    (hg : |r - 1| ≤ Real.sqrt s * L) :
    leaf (s / L) L⁻¹ r ^ 2 ≤ r ^ 2 + 16 * s := by
  have hp := cutoff_pos hL
  obtain ⟨hx, hx'⟩ := inv_cutoff hL
  have hinc : s / L ≤ L⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left hx.le hs'
  have hl := abs_le.mp hg
  have hsq := Real.sq_sqrt hs.le
  by_cases hl' : r < L⁻¹
  · have hsmall : 3 * L⁻¹ ≤ 4 * Real.sqrt s := by
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc, inv_mul_cancel₀ hp.ne']
      linarith only [hl.1, hl', hx']
    have hu : leaf (s / L) L⁻¹ r ≤ 4 * Real.sqrt s := by
      rw [leaf, ite_eq_left hl']
      linarith
    have hb := pow_le_pow_left₀ (hr.le.trans (leaf_le hs hL r)) hu 2
    nlinarith only [hb, hsq, sq_nonneg r]
  have hroot : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr hs'
  have hrL : r ≤ 2 * L := by
    linarith only [hl.2, hL, mul_le_mul_of_nonneg_right hroot hp.le]
  have ht : r * (s / L) ≤ 2 * s := by
    refine (mul_le_mul_of_nonneg_right hrL (by positivity : 0 ≤ s / L)).trans_eq ?_
    field_simp
  have hinc' : s / L ≤ s := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_right hs.le (by linarith)
  have hs2 : (s / L) ^ 2 ≤ s :=
    (pow_le_pow_left₀ (by positivity) hinc' 2).trans (by nlinarith)
  rw [leaf, ite_eq_right hl', add_zero]
  nlinarith only [ht, hs2, hs]

theorem positive_change (G : Graph N V E) (hs : 0 < s) (hL : 4 ≤ L)
    (X : Finset V) (Y : Finset E) (hp : Positive p) : Positive (change G s L X Y p) := by
  constructor
  · intro e
    rw [center]
    refine add_pos_of_pos_of_nonneg (hp.1 e) ?_
    split_ifs
    exacts [(inv_cutoff hL).1.le, le_rfl]
  intro i
  rw [tip]
  split_ifs
  exacts [(hp.2 i).trans_le (leaf_le hs hL _), hp.2 i]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate
end
