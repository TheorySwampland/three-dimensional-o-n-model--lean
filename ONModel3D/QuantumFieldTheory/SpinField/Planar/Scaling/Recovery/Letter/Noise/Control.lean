module

public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! A globally Lipschitz first derivative controls the difference
of two Taylor remainders on a ball and the effect of a common
translation on any secant of the response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Noise

open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Control (f : E → ℝ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  diff : Differentiable ℝ f
  slope : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x-y‖

def error (f : E → ℝ) (x z : E) := f (x+z) - f x - fderiv ℝ f x z

variable {f : E → ℝ} {L r : ℝ} {u v : E}

theorem Control.secant (h : Control f L) (x : E) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    |error f x u - error f x v| ≤ L * r * ‖u-v‖ := by
  have hm (z : E) (hz : z ∈ closedBall x r) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ L * r :=
    (h.slope z x).trans (mul_le_mul_of_nonneg_left
      (by rwa [mem_closedBall,dist_eq_norm] at hz) h.nonneg)
  have hb := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => h.diff z) hm
    (show x+v ∈ closedBall x r by rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left])
    (show x+u ∈ closedBall x r by rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left])
  rw [add_sub_add_left_eq_sub,map_sub,Real.norm_eq_abs] at hb
  refine le_of_eq_of_le (congrArg abs ?_) hb
  unfold error
  abel

theorem Control.error_le (h : Control f L) (x : E) (hu : ‖u‖ ≤ r) :
    |error f x u| ≤ L * r * r := by
  have hr := (norm_nonneg _).trans hu
  have he := h.secant x hu (show ‖(0:E)‖ ≤ r by rwa [norm_zero])
  rw [show error f x 0 = 0 by simp [error],sub_zero,sub_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_left hu (mul_nonneg h.nonneg hr))

theorem Control.translate (h : Control f L) (x y z : E) :
    |(f (x+z) - f (y+z)) - (f x - f y)| ≤ L * ‖z‖ * ‖x-y‖ := by
  let g (u : E) := f (u+z) - f u
  have hd (u : E) : HasFDerivAt g (fderiv ℝ f (u+z) - fderiv ℝ f u) u :=
    ((hasFDerivAt_comp_add_right z).mpr (h.diff (u+z)).hasFDerivAt).sub (h.diff u).hasFDerivAt
  have hb (u : E) : ‖fderiv ℝ g u‖ ≤ L * ‖z‖ := by
    rw [(hd u).fderiv]
    simpa only [add_sub_cancel_left] using h.slope (u+z) u
  have ha := (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => (hd u).differentiableAt) (fun u _ => hb u) (Set.mem_univ y) (Set.mem_univ x)
  rw [Real.norm_eq_abs] at ha
  refine le_of_eq_of_le (congrArg abs ?_) ha
  unfold g
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Noise
end
