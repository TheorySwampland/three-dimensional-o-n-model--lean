module

public import ONModel3D.StatisticalMechanics.Susceptibility.Ray.Definition
public import ONModel3D.StatisticalMechanics.LeeYang.Pressure
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Along a nonnegative axial field, the logarithmic partition derivative
is the field strength times its transverse quadratic form. The zero-field
kernel therefore bounds the full logarithmic gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Ray

open LeeYang
open Stiffness.Slab (act continuous_act kernel_ward kernel_anti kernel_nonneg)
open ExternalField.Decay (mean_combine continuous_coord)

variable {V E : Type} [Fintype V] [Fintype E] (u v : E → V)
  {J : E → ℝ} {w : V → ℝ}

def action (J : E → ℝ) (w : V → ℝ) := act (N := 2) 0 u v J w

def Z (J : E → ℝ) (w : V → ℝ) := LeeYang.partition (action u v J w)

theorem Z_pos (J : E → ℝ) (w : V → ℝ) : 0 < Z u v J w :=
  LeeYang.partition_pos (continuous_act _ _ _ _ _)

theorem T_nonneg (hJ : ∀ e, 0 ≤ J e) (w : V → ℝ) (x y : V) : 0 ≤ T u v J w x y :=
  kernel_nonneg (by decide) hJ _ _

theorem T_anti (hJ : ∀ e, 0 ≤ J e) (hw : ∀ x, 0 ≤ w x) (x y : V) :
    T u v J w x y ≤ T u v J 0 x y :=
  kernel_anti (by decide) (by decide) (by decide) hJ (fun _ => le_rfl) hw _ _

theorem total_nonneg (hJ : ∀ e, 0 ≤ J e) (hw : ∀ x, 0 ≤ w x) :
    0 ≤ total (T u v J 0) w :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hw x) (hw y)) (T_nonneg u v hJ 0 x y)

theorem scale_action (J : E → ℝ) (w : V → ℝ) (t : ℝ) :
    action u v J (fun x => t * w x) =
      fun σ => action u v J 0 σ + t * projection w 0 σ := by
  funext σ
  simp [action, act, projection, Finset.mul_sum, mul_assoc]

theorem response (J : E → ℝ) (w : V → ℝ) (t : ℝ) :
    mean (action u v J (fun x => t * w x)) (projection w 0) =
      t * total (T u v J (fun x => t * w x)) w := by
  let H := action u v J (fun x => t * w x)
  have hH : Continuous H := continuous_act _ _ _ _ _
  have h := mean_combine hH w (fun _ => 0) (fun x σ => (σ x).val 0) (fun x σ => (σ x).val 0)
    (fun _ => continuous_coord _ _) (fun _ => continuous_coord _ _)
  simp only [zero_mul, add_zero] at h
  refine h.trans ?_
  rw [total, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold H action
  rw [kernel_ward (i := (0 : Fin (2 : ℕ+))) (j := 1) (by decide), Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by unfold T; ring

theorem log_deriv (J : E → ℝ) (w : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s => Real.log (Z u v J (fun x => s * w x)))
      (t * total (T u v J (fun x => t * w x)) w) t := by
  rw [← response]
  simp only [Z, scale_action]
  exact log_partition_deriv (continuous_act _ _ _ _ _) (continuous_projection _ _) _

theorem total_le (hJ : ∀ e, 0 ≤ J e) (hw : ∀ x, 0 ≤ w x) {t : ℝ} (ht : 0 ≤ t) :
    total (T u v J (fun x => t * w x)) w ≤ total (T u v J 0) w :=
  Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (T_anti u v hJ (fun z => mul_nonneg ht (hw z)) _ _) (mul_nonneg (hw x) (hw y))

theorem log_le (hJ : ∀ e, 0 ≤ J e) (hw : ∀ x, 0 ≤ w x) :
    Real.log (Z u v J w) ≤ Real.log (Z u v J 0) + total (T u v J 0) w / 2 := by
  let c := total (T u v J 0) w
  let F (s : ℝ) := Real.log (Z u v J (fun x => s * w x)) - s^2 * c / 2
  have hd (s : ℝ) : HasDerivAt F (s * total (T u v J (fun x => s * w x)) w - s * c) s := by
    refine ((log_deriv u v J w s).fun_sub
      (((hasDerivAt_pow 2 s).mul_const c).div_const 2)).congr_deriv ?_
    norm_num
    ring
  have hm : AntitoneOn F (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    intro x hx
    have hx0 : 0 ≤ x := (interior_subset hx).1
    rw [(hd x).deriv, sub_nonpos]
    exact mul_le_mul_of_nonneg_left (total_le u v hJ hw hx0) hx0
  have h := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp [F, c] at h
  exact h

theorem Z_le (hJ : ∀ e, 0 ≤ J e) (hw : ∀ x, 0 ≤ w x) :
    Z u v J w ≤ Z u v J 0 * Real.exp (total (T u v J 0) w / 2) := by
  rw [← Real.log_le_log_iff (Z_pos u v _ _) (mul_pos (Z_pos u v _ _) (Real.exp_pos _)),
    Real.log_mul (Z_pos u v _ _).ne' (Real.exp_pos _).ne', Real.log_exp]
  exact log_le u v hJ hw

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Ray
end
