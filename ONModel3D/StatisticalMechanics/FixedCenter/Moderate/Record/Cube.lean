module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Regular

/-! The matrix of the block averages has unit row and column sums, so its adjoint does not
increase the square norm. See research/critical-state/work/moderate.md, section 三,
item 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge
open Domination (block cell card_cube)
variable {k : ℕ} {R : ℕ}

/-- The share of the site `t` in the block of side `R` at `y`. -/
def share (R : ℕ) (y t : DyadicTorus k) : ℝ :=
  ((R : ℝ) ^ 3)⁻¹ * ∑ v : Fin 3 → Fin R, if y + cell k (fun i => v i) = t then 1 else 0

/-- The matrix of the differences between the sites and their blocks. -/
def defect (R : ℕ) (y t : DyadicTorus k) : ℝ := (if t = y then 1 else 0) - share R y t

theorem share_nonneg (y t : DyadicTorus k) : 0 ≤ share R y t :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => by split_ifs <;> norm_num)

theorem sum_share (u : DyadicTorus k → ℝ) (y : DyadicTorus k) :
    ∑ t, share R y t * u t = block R u y := by
  simp only [share, block, mul_assoc, ← Finset.mul_sum, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem sum_defect (u : DyadicTorus k → ℝ) (y : DyadicTorus k) :
    ∑ t, defect R y t * u t = u y - block R u y := by
  simp only [defect, sub_mul, Finset.sum_sub_distrib, sum_share]
  simp

theorem sum_row (hR : 0 < R) (y : DyadicTorus k) : ∑ t, share R y t = 1 := by
  have h := sum_share (R := R) (fun _ => 1) y
  simp only [mul_one] at h
  have hc : (R : ℝ) ^ 3 ≠ 0 := by positivity
  rw [h, block, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cube, mul_one,
    inv_mul_cancel₀ hc]

theorem sum_column (hR : 0 < R) (t : DyadicTorus k) : ∑ y, share R y t = 1 := by
  have hc : (R : ℝ) ^ 3 ≠ 0 := by positivity
  simp only [share, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (v : Fin 3 → Fin R) :
      ∑ y : DyadicTorus k, (if y + cell k (fun i => v i) = t then (1 : ℝ) else 0) = 1 := by
    simp only [← eq_sub_iff_add_eq]
    simp
  simp only [h]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cube, mul_one, inv_mul_cancel₀ hc]

/-- The adjoint of the difference matrix is bounded. -/
theorem defect_norm_le (hR : 0 < R) (w : DyadicTorus k → ℝ) :
    ∑ t, (∑ y, w y * defect R y t) ^ 2 ≤ 4 * ∑ y, w y ^ 2 := by
  have h1 (t : DyadicTorus k) : ∑ y, w y * defect R y t = w t - ∑ y, w y * share R y t := by
    simp only [defect, mul_sub, Finset.sum_sub_distrib]
    simp
  have h2 (t : DyadicTorus k) : (∑ y, w y * share R y t) ^ 2 ≤ ∑ y, w y ^ 2 * share R y t := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun y => w y * share R y t) (f := fun y => w y ^ 2 * share R y t)
        (g := fun y => share R y t) (fun y _ => mul_nonneg (sq_nonneg _) (share_nonneg y t))
          (fun y _ => share_nonneg y t) fun y _ => le_of_eq (by ring)
    rwa [sum_column hR, mul_one] at h
  have h3 : ∑ t, ∑ y, w y ^ 2 * share R y t = ∑ y, w y ^ 2 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_row hR, mul_one]
  calc ∑ t, (∑ y, w y * defect R y t) ^ 2
      ≤ ∑ t, (2 * w t ^ 2 + 2 * ∑ y, w y ^ 2 * share R y t) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [h1]
        nlinarith [h2 t, sq_nonneg (w t + ∑ y, w y * share R y t)]
    _ = 4 * ∑ y, w y ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3]
        ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
