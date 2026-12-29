module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Derivative

/-! A vector norm bound from scalar derivatives on point words.
The mean value theorem is applied to each finite linear combination
before taking a limit of test vectors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical QFTInfra.CFT Stress Stress.Insertion.Radial
open scoped RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ h C : ℝ}
    {F D : ℝ → Space G Δ} {t : ℝ}

private theorem weak_lift (hd : ∀ w : Word, HasDerivAt (fun x => ⟪vector G Δ w,F x⟫)
    ⟪vector G Δ w,D t⟫ t) (p : Raw) :
    HasDerivAt (fun x => ⟪lift G Δ p,F x⟫) ⟪lift G Δ p,D t⟫ t := by
  rw [← lin_vector,lin_combine]
  simp only [combine,sum_inner,real_inner_smul_left]
  exact HasDerivAt.fun_sum fun i _ => (hd i.val).const_mul (p i.val)

theorem weak_bound (hh : 0 ≤ h)
    (hd : ∀ t ∈ Set.Icc (0:ℝ) h, ∀ w : Word,
      HasDerivAt (fun x => ⟪vector G Δ w,F x⟫) ⟪vector G Δ w,D t⟫ t)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) h, ‖D t‖ ≤ C) :
    ‖F h - F 0‖ ≤ C * h := by
  have bound (z : Space G Δ) : ‖⟪z,F h - F 0⟫‖ ≤ ‖z‖ * (C*h) := by
    refine (dense_lift G Δ).induction_on
      (p := fun z => ‖⟪z,F h - F 0⟫‖ ≤ ‖z‖ * (C*h)) z
      (isClosed_le (by fun_prop) (by fun_prop)) fun p => ?_
    have hi : ∀ t ∈ Set.Icc (0:ℝ) h,
        HasDerivWithinAt (fun x => ⟪lift G Δ p,F x⟫)
          ⟪lift G Δ p,D t⟫ (Set.Icc (0:ℝ) h) t :=
      fun t ht => (weak_lift (hd t ht) p).hasDerivWithinAt
    have hj (t : ℝ) (ht : t ∈ Set.Ico 0 h) : ‖⟪lift G Δ p,D t⟫‖ ≤ ‖lift G Δ p‖ * C :=
      (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left
        (hb t (Set.Ico_subset_Icc_self ht)) (norm_nonneg _))
    rw [inner_sub_right,← mul_assoc]
    simpa only [sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment'
      hi hj h (Set.right_mem_Icc.mpr hh)
  have he := bound (F h - F 0)
  rw [real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _),sq] at he
  by_cases hz : F h - F 0 = 0
  · rw [hz,norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans (hb 0 (Set.left_mem_Icc.mpr hh))) hh
  exact le_of_mul_le_mul_left he (norm_pos_iff.mpr hz)

theorem weak_error (hh : 0 ≤ h)
    (hd : ∀ t ∈ Set.Icc (0:ℝ) h, ∀ w : Word,
      HasDerivAt (fun x => ⟪vector G Δ w,F x⟫) ⟪vector G Δ w,D t⟫ t)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) h, ‖D t - D 0‖ ≤ C) :
    ‖F h - F 0 - h • D 0‖ ≤ C * h := by
  have he : F h - F 0 - h • D 0 = (F h - h • D 0) - (F 0 - (0:ℝ) • D 0) := by
    rw [zero_smul,sub_zero,sub_right_comm]
  rw [he]
  refine weak_bound (F := fun x => F x - x • D 0) (D := fun x => D x - D 0) hh ?_ hb
  intro t ht w
  simp only [inner_sub_right,real_inner_smul_right]
  simpa only [one_mul] using (hd t ht w).fun_sub
    ((hasDerivAt_id' t).mul_const ⟪vector G Δ w,D 0⟫)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
