module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Label

/-! Remove one named end in the sum over ordered labels. At repeated sites every choice has its own copy of the common window weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open Sector
variable {I : Type} [Fintype I] [DecidableEq I] (w : I → ℝ)

def release (b : I) (F : (I → ℕ) → ℝ) (n : I → ℕ) :=
  (n b : ℝ) * F (n - Pi.single b 1)

omit [Fintype I] in
theorem release_add (b i : I) (F : (I → ℕ) → ℝ) (n : I → ℕ) :
    release b F (n + Pi.single i 1) =
      release b (fun m => F (m + Pi.single i 1)) n + if i = b then F n else 0 := by
  by_cases he : i = b
  · subst i
    have hh : n + Pi.single b 1 - Pi.single b 1 = n := by
      ext j; simp only [Pi.add_apply,Pi.sub_apply,Nat.add_sub_cancel]
    rw [release,release,hh,ite_eq_left rfl,Pi.add_apply,Pi.single_eq_same,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul]
    by_cases hz : n b = 0
    · simp [hz]
    rw [restore_single hz]
  have hh : n + Pi.single i 1 - Pi.single b 1 = n - Pi.single b 1 + Pi.single i 1 := by
    ext j
    by_cases hj : j = b
    · subst j
      simp [(Ne.symm he)]
    simp [hj]
  rw [release,release,hh,ite_eq_right he,Pi.add_apply,Pi.single_eq_of_ne (Ne.symm he),add_zero,add_zero]

theorem release_labels (k : ℕ) (b : I) (F : (I → ℕ) → ℝ) :
    labelSum w (k+1) (release b F) = ((k:ℝ)+1) * w b * labelSum w k F := by
  induction k generalizing F with
  | zero =>
    simp only [labelSum_one,release,Nat.cast_zero,zero_add,one_mul]
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · have hz : (Pi.single b 1 : I → ℕ) - Pi.single b 1 = 0 := funext fun _ => Nat.sub_self _
      simp [hz,labelSum_zero]
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi.symm,Nat.cast_zero,zero_mul,mul_zero]
  | succ k ih =>
    rw [labelSum_succ]
    have h (i : I) :
        labelSum w (k+1) (fun n => release b F (n + Pi.single i 1)) =
          ((k:ℝ)+1)*w b * labelSum w k (fun m => F (m + Pi.single i 1)) +
            if i = b then labelSum w (k+1) F else 0 := by
      simp only [release_add,labelSum_add,ih]
      split
      · rfl
      · have hz : labelSum w (k+1) (fun _ => 0) = 0 := by
          simpa only [zero_mul] using labelSum_mul w (k+1) 0 F
        rw [hz]
    simp_rw [h,mul_add,mul_ite,mul_zero]
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq' Finset.univ b,ite_eq_left (Finset.mem_univ _),
      Nat.cast_succ,add_mul (((k:ℝ)+1)) 1,add_mul _ (1*w b),one_mul]
    congr 1
    rw [labelSum_succ,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
