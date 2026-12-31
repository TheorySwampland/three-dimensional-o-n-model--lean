module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Split
import Mathlib.Tactic

/-! The absolute coefficient matrix supplies a summable edge between
the two sites of a form. Each of the three trees linking that edge
to two scores therefore has a uniform row bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form

open Finset

variable {T : Type} [Fintype T] [Nonempty T] {B K : ℝ} {a b : T → T → ℝ}

omit [Nonempty T] in
theorem reorder (u : T → T → T → ℝ) :
    (∑ x, ∑ y, ∑ z, u x y z) = ∑ z, ∑ x, ∑ y, u x y z := by
  rw [sum_comm (f := fun z x => ∑ y, u x y z)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem row_pair (hb : Rows b B) {f : T → ℝ} (hf : ∀ i, 0 ≤ f i) (hs : ∑ i, f i ≤ K) :
    ∑ x, ∑ y, b x y * (f x + f y) ≤ 2 * B * K := by
  have hl (i : T) : ∑ j, b i j * f i ≤ B * f i := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hb.row i) (hf i)
  have hh : ∑ i, ∑ j, b i j * f i ≤ B * K :=
    (sum_le_sum fun i _ => hl i).trans (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hs hb.K_nonneg)
  have he : (∑ x, ∑ y, b x y * f y) = ∑ i, ∑ j, b i j * f i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (· * f i) (hb.symm j i)
  simp only [mul_add,sum_add_distrib]
  rw [he, mul_assoc, two_mul]
  exact add_le_add hh hh

def bridge (b a : T → T → ℝ) (i j : T) :=
  ∑ x, ∑ y, b x y * tree (two a i x y) (two a j x y) (a i j)

theorem sum_bridge (hb : Rows b B) (ha : Rows a K) (i : T) :
    ∑ j, bridge b a i j ≤ 8 * B * K ^ 2 := by
  have hB := hb.K_nonneg
  have hK := ha.K_nonneg
  have hu (j : T) : (∑ x, ∑ y, b x y * two a j x y) ≤ 2 * B * K :=
    row_pair hb (ha.nonneg j) (ha.row j)
  have hv : (∑ x, ∑ y, b x y * ∑ j, a i j * two a j x y) ≤ K * (2 * B * K) := by
    simp only [mul_sum, mul_left_comm (b _ _) (a _ _)]
    rw [reorder]
    simp only [← mul_sum]
    refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hu j) (ha.nonneg i j)).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (ha.row i) (by positivity)
  unfold bridge
  rw [← reorder]
  simp only [← mul_sum]
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (ha.sum_tree i x y) (hb.nonneg x y)).trans ?_
  simp only [mul_add, sum_add_distrib, mul_left_comm (b _ _) (3*K), ← mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hu i) (by positivity : 0 ≤ 3*K)) hv).trans_eq
    (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form
end
