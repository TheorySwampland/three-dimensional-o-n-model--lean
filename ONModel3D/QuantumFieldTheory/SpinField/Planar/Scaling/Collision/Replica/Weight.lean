module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Weight.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Cross.Add
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Operation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Separate.Cross

/-! A weighted pairing bound for a finite sheet. Follow one negative
label and restore the residual radii. Every choice of its positive
partner is counted, including repetitions at a common vertex. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Weight

open NonGaussian.Bridge Sector
open Collision.Group (total total_eq_zero total_sub_single)

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E) {α β : I → ℝ}

private theorem remove [DecidableEq I] (p n : I → ℕ) {j : I} (hj : n j ≠ 0) :
    residual g 1 p n ≤ ∑ i, (p i:ℝ) * response g 1 i j *
      residual g 1 (p - Pi.single i 1) (n - Pi.single j 1) := by
  have h := Group.follow_external g zero_le_one j p (n - Pi.single j 1) 0
  simpa only [add_zero,Group.follow_residual g zero_le_one,restore_single hj] using h

theorem prod_remove [DecidableEq I] (α : I → ℝ) {p : I → ℕ} {i : I} (hi : p i ≠ 0) :
    prod α (p - Pi.single i 1) * α i = prod α p := by
  calc
    _ = prod α (p - Pi.single i 1) * prod α (Pi.single i 1) := by rw [prod_single]
    _ = _ := by rw [← prod_add,restore_single hi]

/-- Only pairs supported by the two given groups need to satisfy the
weight bound. Zero weights and empty or unbalanced groups are allowed. -/
theorem weighted (hα : 0 ≤ α) (hβ : 0 ≤ β) (p n : I → ℕ)
    (h : ∀ i j, p i ≠ 0 → n j ≠ 0 → response g 1 i j ≤ α i * β j) :
    residual g 1 p n ≤ ((total p).factorial : ℝ) * (prod α p * prod β n) := by
  classical
  by_cases he : total p = total n
  · induction hk : total p generalizing p n with
    | zero =>
      rw [total_eq_zero.mp hk,total_eq_zero.mp (he.symm.trans hk),residual_zero,
        prod_zero,prod_zero,Nat.factorial_zero,Nat.cast_one,one_mul,one_mul]
    | succ k ih =>
      have hn : n ≠ 0 := fun hn => by rw [hn,Group.total_zero] at he; omega
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
      have hnj := total_sub_single (Nat.pos_of_ne_zero hj)
      let M := (k.factorial:ℝ) * (prod α p * prod β n)
      refine (remove g p n hj).trans ((Finset.sum_le_sum
        (g := fun i => (p i:ℝ) * M) ?_).trans_eq ?_)
      · intro i _
        by_cases hi : p i = 0
        · simp only [hi,Nat.cast_zero,zero_mul,le_refl]
        have hpi := total_sub_single (Nat.pos_of_ne_zero hi)
        have ht := ih (p - Pi.single i 1) (n - Pi.single j 1)
          (fun u v hu hv => h u v
            (by intro e; simp [e] at hu) (by intro e; simp [e] at hv))
          (by omega) (by omega)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ((mul_le_mul (h i j hi hj) ht
          (residual_nonneg ..) (mul_nonneg (hα i) (hβ j))).trans_eq ?_) (Nat.cast_nonneg _)
        unfold M
        calc
          _ = (k.factorial:ℝ) * ((prod α (p - Pi.single i 1) * α i) *
              (prod β (n - Pi.single j 1) * β j)) := by ring
          _ = _ := by rw [prod_remove α hi,prod_remove β hj]
      · rw [← Finset.sum_mul,← Nat.cast_sum]
        change (total p:ℝ) * M = _
        rw [hk,Nat.factorial_succ,Nat.cast_mul,mul_assoc]
  rw [Group.residual_unbalanced g he 1]
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (prod_nonneg hα _) (prod_nonneg hβ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Weight
