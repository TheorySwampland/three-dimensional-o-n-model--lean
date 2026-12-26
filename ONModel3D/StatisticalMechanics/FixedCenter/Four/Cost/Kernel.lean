module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Average

/-! The row identity on the full table bounds the total transverse
kernel without introducing a quadratic volume factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost

open Finset MeasureTheory LeeYang PhaseDiagram Moderate
open Chance (selected both force vacant)
open scoped Classical

variable {T : Type} [Fintype T] [DecidableEq T]
  {N : ℕ+} {a b : Fin N}

variable {c d : Fin N} {H : Space N T → ℝ} {β h s t L p M C : ℝ}

open LayerBridge.Capacity (mean_const_mul)
open Variance (chance)

variable {hab : a ≠ b}

namespace Model

variable (g : Model hab H h)
include g

theorem base_nonneg (i j : T) : 0 ≤ base hab H i j :=
  Record.mean_nonneg (g.kernel_nonneg i j univ)

theorem base_row (i : T) : h * (∑ j, base hab H i j) ≤ 1 := by
  have hc (j : T) : Continuous fun σ => h * kernel hab H univ i j σ :=
    (g.continuous_kernel univ i j).const_mul h
  rw [mul_sum]
  simp only [base, ← mean_const_mul]
  rw [← Compare.mean_sum g.cont univ (F := fun j σ => h * kernel hab H univ i j σ)
    (fun j _ => hc j)]
  simp_rw [g.sum_kernel]
  exact LayerBridge.Capacity.mean_le g.cont (g.continuous_mag univ i)
    fun σ => (g.basic univ σ).x_le i

theorem base_sum : h * (∑ i, ∑ j, base hab H i j) ≤ Fintype.card T := by
  rw [mul_sum]
  exact (sum_le_sum fun i _ => g.base_row i).trans_eq (by simp)

theorem expense_nonneg (hp : 0 < p) (hp₁ : p ≤ 1/2) (ht : 0 < t) (hL : 8 ≤ L)
    (hM : 0 ≤ M) (hh : 0 < h) :
    0 ≤ chance p H (fun ω σ => Upper.expense h t M (data hab H t L ω σ)) := by
  rw [g.sum_price ht hL]
  exact mul_nonneg hM (add_nonneg
    (mul_nonneg ht.le (sum_nonneg fun i _ => g.diagonal_nonneg hp hp₁ ht hL i))
    (mul_nonneg hh.le (sum_nonneg fun i _ => sum_nonneg fun j _ => g.joint_nonneg hp hp₁ ht hL i j)))

end Model

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost
end
