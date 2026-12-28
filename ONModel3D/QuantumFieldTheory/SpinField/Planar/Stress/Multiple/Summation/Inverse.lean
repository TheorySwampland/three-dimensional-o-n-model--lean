module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation.Definition
public import Mathlib.Algebra.BigOperators.Module

/-! # Causal inverse of a single backward difference -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation

open Finset

variable {ι E : Type*} [DecidableEq ι] [AddCommGroup E] [Module ℝ E]

/-- The inverse is a finite geometric convolution at any given index. -/
def restore (i : ι) (q : ℝ) (g : (ι → ℕ) → E) (n : ι → ℕ) : E :=
  ∑ k ∈ range (n i + 1), q^k • g (Function.update n i (n i - k))

theorem restore_step (i : ι) (q : ℝ) (g : (ι → ℕ) → E) (n : ι → ℕ) :
    restore i q g n = g n + q • lag i (restore i q g) n := by
  by_cases h : 0 < n i
  · rw [restore, sum_range_succ',add_comm]
    simp only [pow_zero,one_smul,Nat.sub_zero,Function.update_eq_self,
      lag,ite_eq_left h,restore,Function.update_self,Nat.sub_add_cancel h,smul_sum]
    refine congrArg (g n + ·) (Finset.sum_congr rfl fun k _ => ?_)
    rw [pow_succ',mul_smul,Function.update_idem,Nat.sub_sub,add_comm 1]
  · have he : n i = 0 := Nat.eq_zero_of_not_pos h
    have hu : Function.update n i 0 = n := Function.update_eq_self_iff.mpr he.symm
    simp [lag,restore,he,hu]

@[simp] theorem D_restore (i : ι) (q : ℝ) (g : (ι → ℕ) → E) :
    D i q (restore i q g) = g := by
  funext n
  rw [D,restore_step,add_sub_cancel_right]

theorem D_injective (i : ι) (q : ℝ) : Function.Injective (D (E := E) i q) := by
  intro f g h
  have he (k : ℕ) : ∀ n : ι → ℕ, n i = k → f n = g n := by
    induction k with
    | zero =>
      intro n hn
      simpa only [D_apply,hn,lt_self_iff_false,ite_false,smul_zero,sub_zero] using congrFun h n
    | succ k ih =>
      intro n hn
      have hx := ih (Function.update n i k) (Function.update_self ..)
      have hy := congrFun h n
      simp only [D_apply,hn,Nat.succ_pos,ite_true,Nat.add_sub_cancel,hx] at hy
      exact sub_left_inj.mp hy
  exact funext fun n => he (n i) n rfl

@[simp] theorem restore_D (i : ι) (q : ℝ) (f : (ι → ℕ) → E) :
    restore i q (D i q f) = f :=
  D_injective i q (D_restore i q _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation
end
