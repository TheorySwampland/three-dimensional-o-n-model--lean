module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.BlockFourier
public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators

/-! Transpose of the difference of two periodic averages in
continuity/quenched.md, lines 60–66. Translating the summation variable
negates each offset, with no symmetry assumption on the two blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open scoped Pointwise
open Periodic (blockAverage)

variable {T : Type} [AddCommGroup T] [DecidableEq T]

def blockLinear (A : Finset T) : (T → ℝ) →ₗ[ℝ] (T → ℝ) where
  toFun := blockAverage A
  map_add' v w := by
    funext x
    simp only [blockAverage, Pi.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' r v := by
    funext x
    simp only [blockAverage, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    exact mul_left_comm _ _ _

def blockDifference (A B : Finset T) : (T → ℝ) →ₗ[ℝ] (T → ℝ) :=
  blockLinear (-A) - blockLinear (-B)

theorem blockDifference_apply (A B : Finset T) (v : T → ℝ) (x : T) :
    blockDifference A B v x = blockAverage (-A) v x - blockAverage (-B) v x := rfl

variable [Fintype T]

theorem sum_mul_blockAverage (A : Finset T) (v f : T → ℝ) :
    (∑ x, v x * blockAverage A f x) = ∑ x, blockAverage (-A) v x * f x := by
  simp only [blockAverage, Finset.card_neg, Finset.sum_neg_index, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight a) (fun x => (A.card : ℝ)⁻¹ * v (x + -a) * f x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.coe_addRight, add_neg_cancel_right, mul_assoc]
  exact mul_left_comm _ _ _

theorem sum_mul_blockAverage_sub (A B : Finset T) (v f : T → ℝ) :
    (∑ x, v x * (blockAverage A f x - blockAverage B f x)) =
      ∑ x, blockDifference A B v x * f x := by
  simp only [blockDifference_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, sum_mul_blockAverage]

theorem sum_blockDifference {A B : Finset T} (hA : A.Nonempty) (hB : B.Nonempty)
    (v : T → ℝ) : ∑ x, blockDifference A B v x = 0 := by
  have hconst {S : Finset T} (hS : S.Nonempty) (x : T) :
      blockAverage S (fun _ => 1) x = 1 := by
    have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
    simp [blockAverage, hc]
  simpa only [hconst hA, hconst hB, sub_self, mul_zero, Finset.sum_const_zero, mul_one]
    using (sum_mul_blockAverage_sub A B v (fun _ => 1)).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
