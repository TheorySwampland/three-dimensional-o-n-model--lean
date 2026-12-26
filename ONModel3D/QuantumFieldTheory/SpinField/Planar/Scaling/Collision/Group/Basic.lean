module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Definition

/-! Costs for a finite set of labels. Each occurrence of a repeated
label may be chosen for a crossing, even at the same vertex. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group

open NonGaussian.Bridge Sector

variable {I E : Type} [Fintype I]

@[simp] theorem total_zero : total (0 : I → ℕ) = 0 := by simp [total]

theorem total_add (a b : I → ℕ) : total (a + b) = total a + total b := by
  simp only [total, Pi.add_apply, Finset.sum_add_distrib]

theorem total_eq_zero {a : I → ℕ} : total a = 0 ↔ a = 0 := by
  simp [total, funext_iff]

theorem le_total (a : I → ℕ) (i : I) : a i ≤ total a :=
  Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

variable [DecidableEq I]

@[simp] theorem total_single (i : I) (n : ℕ) : total (Pi.single i n) = n := by
  simp [total, Pi.single_apply]

theorem total_sub_single {a : I → ℕ} {i : I} (hi : 0 < a i) :
    total (a - Pi.single i 1) + 1 = total a := by
  have h := congrArg total (Sector.restore_single hi.ne')
  rwa [total_add, total_single] at h

theorem unit_of_total_one {a : I → ℕ} (h : total a = 1) :
    ∃ i : I, a = Pi.single i 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (show a ≠ 0 from fun e => by simp [e] at h)
  have ht := total_sub_single (Nat.pos_of_ne_zero hi)
  have he := total_eq_zero.mp (show total (a - Pi.single i 1) = 0 by omega)
  exact ⟨i, by simpa only [he, zero_add] using (Sector.restore_single hi).symm⟩

variable [Fintype E] (g : Graph I E)

theorem cross_nonneg (q : I → ℝ) (p n a b : I → ℕ) : 0 ≤ cross g q p n a b :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (by positivity) (response_nonneg _ _ _ _)) (residual_nonneg ..)

theorem single_nonneg (q : I → ℝ) (p n a b : I → ℕ) : 0 ≤ single g q p n a b :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (residual_nonneg ..)) (residual_nonneg ..)

theorem twice_nonneg (q : I → ℝ) (p n a b : I → ℕ) : 0 ≤ twice g q p n a b :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (by positivity) (response_nonneg _ _ _ _)) (cross_nonneg ..)

theorem continuous_cross (p n a b : I → ℕ) : Continuous fun q => cross g q p n a b :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_const.mul (continuous_response g i j)).mul (continuous_residual g _ _)

theorem continuous_single (p n a b : I → ℕ) : Continuous fun q => single g q p n a b :=
  continuous_finsetSum _ fun _ _ =>
    (continuous_const.mul (continuous_residual g _ _)).mul (continuous_residual g _ _)

theorem cross_comm (q : I → ℝ) (p n a b : I → ℕ) :
    cross g q p n a b = cross g q b a n p := by
  rw [cross, cross, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [response_comm, residual_comm, add_comm n, add_comm _ a, mul_comm (p j : ℝ)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group
