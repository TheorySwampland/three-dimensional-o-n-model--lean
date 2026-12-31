module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Block
public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Definition
import Mathlib.Tactic

/-! The square of the moving cube average as a symmetric spin quadratic form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Torque

open Finset
open Typical (cube cube_nonempty)
open scoped InnerProductSpace

variable {X : Type} [AddCommGroup X] [DecidableEq X]

/-- The autocorrelation of the uniform cube measure. It counts offsets
with multiplicity, including when a cube wraps around the period. -/
def matrix (p : Site →+ X) (n : ℕ) (i j : X) : ℝ :=
  (∑ u ∈ cube n, ∑ v ∈ cube n, if i - p u + p v = j then (1:ℝ) else 0) /
    ((cube n).card : ℝ) ^ 2

theorem symm (p : Site →+ X) (n : ℕ) (i j : X) :
    matrix p n i j = matrix p n j i := by
  unfold matrix
  rw [sum_comm]
  refine congrArg (· / ((cube n).card : ℝ) ^ 2)
    (sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_)
  have he : i - p u + p v = j ↔ j - p v + p u = i := by
    constructor
    · intro h
      rw [← h]
      abel
    · intro h
      rw [← h]
      abel
  simp only [he]

theorem nonneg (p : Site →+ X) (n : ℕ) (i j : X) : 0 ≤ matrix p n i j :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num) (sq_nonneg _)

variable [Fintype X]

theorem apply_matrix (p : Site →+ X) (n : ℕ) (i : X) (f : X → ℝ) :
    ∑ j, matrix p n i j * f j =
      (∑ u ∈ cube n, ∑ v ∈ cube n, f (i - p u + p v)) / ((cube n).card : ℝ) ^ 2 := by
  simp only [matrix, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  refine congrArg (· / ((cube n).card : ℝ) ^ 2) (sum_congr rfl fun u _ => ?_)
  rw [sum_comm]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

theorem row (p : Site →+ X) {n : ℕ} (hn : 0 < n) (i : X) :
    ∑ j, |matrix p n i j| ≤ 1 := by
  simp_rw [show ∀ j, |matrix p n i j| = matrix p n i j from fun j => abs_of_nonneg (nonneg p n i j)]
  have hc : (0:ℝ) < (cube n).card := Nat.cast_pos.mpr (card_pos.mpr (cube_nonempty hn))
  have ha := apply_matrix p n i (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul] at ha
  rw [ha, ← sq, div_self (by positivity)]

theorem regular (p : Site →+ X) {n : ℕ} (hn : 0 < n) :
    Conditional.Form.Regular (matrix p n) 0 :=
  ⟨symm p n, row p hn, fun _ => by simp⟩

theorem bilinear (p : Site →+ X) (n : ℕ) (f g : X → ℝ) :
    (∑ i, ∑ j, matrix p n i j * (f i * g j)) =
      ∑ x : X, (((cube n).card : ℝ)⁻¹ * ∑ u ∈ cube n, f (x + p u)) *
        (((cube n).card : ℝ)⁻¹ * ∑ v ∈ cube n, g (x + p v)) := by
  have hs (i : X) := apply_matrix p n i (fun j => f i * g j)
  have he (u : Site) :
      (∑ i, ∑ v ∈ cube n, f i * g (i - p u + p v)) =
      ∑ x, ∑ v ∈ cube n, f (x + p u) * g (x + p v) := by
    rw [← Equiv.sum_comp (Equiv.addRight (p u)) (fun i => ∑ v ∈ cube n, f i * g (i - p u + p v))]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  simp_rw [hs]
  rw [← sum_div, sum_comm]
  simp_rw [he]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun x _ => ?_
  simp only [← mul_sum, ← sum_mul]
  ring

theorem value (N : ℕ+) (p : Site →+ X) (n : ℕ) :
    Conditional.Form.value (N := N) (matrix p n) 0 = Shape.block p n := by
  funext σ
  have hb (c : Fin N) := bilinear p n (fun i => (σ i).val c) (fun i => (σ i).val c)
  simp only [Conditional.Form.value, Pi.zero_apply, zero_mul, sum_const_zero, add_zero,
    Shape.block, sq, ← hb]
  rw [sum_comm (s := (univ : Finset (Fin N)))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := (univ : Finset (Fin N)))]
  refine sum_congr rfl fun j _ => ?_
  simp [PiLp.inner_apply, mul_sum, mul_comm]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Torque
end
