module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Physical

/-! The cost of a diagonal endpoint and of two distinct endpoints.
The full off-diagonal sum is bounded by the sum on the entire table. -/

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

structure Invoice (hab : a ≠ b) (H : Space N T → ℝ) (c d : Fin N) (h t L p W : ℝ) : Prop where
  diag : ∀ i, forced p (payment hab H c d h t) i i ≤
    W * (diagonal hab H t L p i + Real.exp (-L/2))
  pair : ∀ i j, i ≠ j → forced p (payment hab H c d h t) i j ≤
    W * (joint hab H t L p i j + Real.exp (-L/2) * base hab H i j)

namespace Invoice

variable {W : ℝ} (B : Invoice hab H c d h t L p W)
include B

theorem diag_sum :
    (∑ i, forced p (payment hab H c d h t) i i) ≤
      W * ((∑ i, diagonal hab H t L p i) + Real.exp (-L/2) * Fintype.card T) := by
  refine (sum_le_sum fun i _ => B.diag i).trans_eq ?_
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_comm _ (Real.exp _)]

theorem pair_sum (g : Model hab H h) (hp : 0 < p) (hp₁ : p ≤ 1/2)
    (ht : 0 < t) (hL : 8 ≤ L) (hW : 0 < W) :
    (∑ i, ∑ j ∈ univ.erase i, forced p (payment hab H c d h t) i j) ≤
      W * ((∑ i, ∑ j, joint hab H t L p i j) +
        Real.exp (-L/2) * ∑ i, ∑ j, base hab H i j) := by
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset i univ) ?_)
  · exact sum_le_sum fun j hj => B.pair i j (mem_erase.mp hj).1.symm
  · exact fun j _ _ => mul_nonneg hW.le (add_nonneg (g.joint_nonneg hp hp₁ ht hL i j)
      (mul_nonneg (Real.exp_pos _).le (g.base_nonneg i j)))

end Invoice

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost
end
