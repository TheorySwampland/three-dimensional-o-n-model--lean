module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair.Definition

/-! A product estimate retaining the actual other sheet, and the
decomposition according to whether the chosen marks agree. A second
mark at the same site still counts if it is a different occurrence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair

open NonGaussian.Bridge Sector

/-- Truncate the first leading term by the full reading before using
the second estimate. This leaves the original readings on both errors. -/
theorem mul_le_main {X Y U V E F : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (he : 0 ≤ E) (hf : 0 ≤ F) (h : X ≤ U + E) (k : Y ≤ V + F) :
    X * Y ≤ U * V + (E * Y + X * F) := by
  have hm : X - E ≤ min X U := le_min (sub_le_self _ he) (sub_le_iff_le_add.mpr h)
  have ht := (mul_le_mul_of_nonneg_right hm hy).trans
    (mul_le_mul_of_nonneg_left k (le_min hx hu))
  linarith only [ht,mul_le_mul_of_nonneg_right (min_le_right X U) hv,
    mul_le_mul_of_nonneg_right (min_le_left X U) hf]

variable {I E : Type} [Fintype I] [DecidableEq I]

/-- Remove just the chosen occurrence. The residual multiplicity remains in the sum. -/
theorem split_count (a : I → ℕ) (i : I) (hi : a i ≠ 0) (P Q : I → ℝ) :
    (∑ j, (a j : ℝ) * P j * Q j) = P i * Q i +
      ∑ j, ((a - Pi.single i 1 : I → ℕ) j : ℝ) * P j * Q j := by
  have hs (j : I) : (a j:ℝ) =
      ((a - Pi.single i 1 : I → ℕ) j : ℝ) + if j = i then 1 else 0 := by
    have h := congrArg (fun u : I → ℕ => (u j:ℝ)) (restore_single hi).symm
    simpa [Pi.single_apply] using h
  simp_rw [hs,add_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),add_comm]

variable [Fintype E] (g : Graph I E)

theorem single_mul_single (p n s t a b : I → ℕ) :
    single g 1 p n a b * single g 1 s t a b =
      pick g p n s t a b + different g p n s t a b := by
  unfold single pick different
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : a i = 0
  · simp only [hi,Nat.cast_zero,zero_mul,add_zero]
  erw [split_count a i hi (fun j => residual g 1 (s + Pi.single j 1) t)
    (fun j => residual g 1 (a - Pi.single j 1) b)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair
