module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Grid.Definition
public import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! The coarse forward difference is the finite sum of all its fine
forward differences. The formula iterates even for repeated axes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Grid

open Finset

variable {I E : Type} [DecidableEq I]

section Algebra

variable [AddCommGroup E]

def stencil (b : ℕ) : List I → ((I → ℤ) → E) → (I → ℤ) → E
  | [], F => F
  | i :: w, F => fun x => ∑ j ∈ range b, stencil b w F (x+j • axis i)

omit [DecidableEq I] in
theorem fwdDiff_nsmul_eq_sum (b : ℕ) (u : I → ℤ) (F : (I → ℤ) → E) (x : I → ℤ) :
    fwdDiff (b • u) F x = ∑ j ∈ range b, fwdDiff u F (x+j • u) := by
  calc
    _ = F (x+b • u)-F (x+0 • u) := by simp [fwdDiff]
    _ = _ := by
      rw [← sum_range_sub (fun j => F (x+j • u)) b]
      refine sum_congr rfl fun j _ => ?_
      rw [fwdDiff,add_nsmul,one_nsmul,add_assoc]

theorem fwdDiff_stencil (b : ℕ) (w : List I) (u : I → ℤ) (F : (I → ℤ) → E) :
    fwdDiff u (stencil b w F) = stencil b w (fwdDiff u F) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext x
    simp only [fwdDiff,stencil,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [add_right_comm x u]
    exact congrFun ih (x+j • axis i)

theorem strideDiff_stencil (b : ℕ) (w : List I) (F : (I → ℤ) → E) :
    strideDiff b w F = stencil b w (difference w F) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext x
    rw [strideDiff,ih,fwdDiff_nsmul_eq_sum]
    simp only [fwdDiff_stencil,stencil,strideDiff,one_nsmul]

theorem strideDiff_dilate (b : ℕ) (w : List I) (F : (I → ℤ) → E) (x : I → ℤ) :
    difference w (fun y => F (b • y)) x = strideDiff b w F (b • x) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    simp only [strideDiff,one_nsmul,fwdDiff,ih,smul_add]

theorem strideDiff_sub (b : ℕ) (w : List I) (F G : (I → ℤ) → E) (x : I → ℤ) :
    strideDiff b w (fun y => F y-G y) x = strideDiff b w F x-strideDiff b w G x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    simp only [strideDiff,fwdDiff,ih]
    abel

theorem stencil_sub (b : ℕ) (w : List I) (F G : (I → ℤ) → E) (x : I → ℤ) :
    stencil b w (fun y => F y-G y) x = stencil b w F x-stencil b w G x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => simp only [stencil,ih,sum_sub_distrib]

theorem stencil_const [Module ℝ E] (b : ℕ) (w : List I) (c : E) (x : I → ℤ) :
    stencil b w (fun _ => c) x = (b:ℝ)^w.length • c := by
  induction w generalizing x with
  | nil => simp [stencil]
  | cons i w ih =>
    rw [stencil]
    simp only [ih,sum_const,card_range,List.length_cons,pow_succ']
    rw [← smul_smul,Nat.cast_smul_eq_nsmul]

end Algebra

section Norm

variable [Fintype I] [NormedAddCommGroup E]

theorem norm_axis_le (i : I) : ‖axis i‖ ≤ 1 := by
  simpa only [axis,Pi.norm_single,Int.norm_eq_abs,Int.cast_one,abs_one] using (le_rfl : (1:ℝ) ≤ 1)

private theorem axis_step_dist (j : ℕ) (i : I) (x : I → ℤ) :
    ‖(x+j • axis i)-x‖ ≤ j := by
  rw [add_sub_cancel_left]
  exact norm_nsmul_le.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (norm_axis_le i))

theorem norm_strideDiff_le (d : ℕ) (w : List I) (F : (I → ℤ) → E) (x : I → ℤ)
    {C : ℝ} (h : ∀ z, ‖z-x‖ ≤ (d:ℝ)*w.length → ‖F z‖ ≤ C) :
    ‖strideDiff d w F x‖ ≤ (2:ℝ)^w.length*C := by
  induction w generalizing x with
  | nil => exact (h x (by simp)).trans_eq (by simp)
  | cons i w ih =>
    rw [strideDiff,fwdDiff]
    have hx (z : I → ℤ) (hz : ‖z-x‖ ≤ (d:ℝ)*w.length) : ‖F z‖ ≤ C := by
      refine h z (hz.trans ?_)
      simp only [List.length_cons,Nat.cast_succ,mul_add,mul_one]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hy (z : I → ℤ) (hz : ‖z-(x+d • axis i)‖ ≤ (d:ℝ)*w.length) : ‖F z‖ ≤ C := by
      have htri : ‖z-x‖ ≤ ‖z-(x+d • axis i)‖+‖(x+d • axis i)-x‖ := by
        simpa only [dist_eq_norm] using dist_triangle z (x+d • axis i) x
      refine h z (htri.trans ?_)
      simp only [List.length_cons,Nat.cast_succ,mul_add,mul_one]
      exact add_le_add hz (axis_step_dist d i x)
    calc
      _ ≤ ‖strideDiff d w F (x+d • axis i)‖+‖strideDiff d w F x‖ := norm_sub_le ..
      _ ≤ (2:ℝ)^w.length*C+2^w.length*C := add_le_add (ih _ hy) (ih _ hx)
      _ = _ := by rw [List.length_cons,pow_succ']; ring

theorem norm_stencil_le (b : ℕ) (w : List I) (F : (I → ℤ) → E) (x : I → ℤ)
    {C : ℝ} (h : ∀ z, ‖z-x‖ ≤ (b:ℝ)*w.length → ‖F z‖ ≤ C) :
    ‖stencil b w F x‖ ≤ (b:ℝ)^w.length*C := by
  induction w generalizing x with
  | nil => exact (h x (by simp)).trans_eq (by simp)
  | cons i w ih =>
    rw [stencil]
    refine (norm_sum_le _ _).trans ?_
    have hs (j : ℕ) (hj : j ∈ range b) :
        ‖stencil b w F (x+j • axis i)‖ ≤ (b:ℝ)^w.length*C := by
      apply ih (x+j • axis i)
      intro z hz
      have htri : ‖z-x‖ ≤ ‖z-(x+j • axis i)‖+‖(x+j • axis i)-x‖ := by
        simpa only [dist_eq_norm] using dist_triangle z (x+j • axis i) x
      refine h z (htri.trans ?_)
      simp only [List.length_cons,Nat.cast_succ,mul_add,mul_one]
      exact add_le_add hz ((axis_step_dist j i x).trans (Nat.cast_le.mpr (mem_range.mp hj).le))
    refine (sum_le_sum hs).trans_eq ?_
    simp only [sum_const,card_range,nsmul_eq_mul,List.length_cons,pow_succ']
    ring

end Norm
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Grid
end
