module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Derivative bounds on concentric balls in complex normed spaces.
They are independent of the number of variables in a layer. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Cauchy

open Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

structure Disk (f : E → F) (r M : ℝ) : Prop where
  nonneg : 0 ≤ M
  analytic : ∀ x, ‖x‖ ≤ r → AnalyticAt ℂ f x
  bound : ∀ x, ‖x‖ ≤ r → ‖f x‖ ≤ M

namespace Disk

variable {f : E → F} {r d M : ℝ} (h : Disk f (r+d) M) (hd : 0 < d)
include h hd

theorem estimate {x : E} (hx : ‖x‖ ≤ r) : ‖fderiv ℂ f x‖ ≤ 2*M/d := by
  have he (y : E) (hy : y ∈ ball x d) : ‖y‖ ≤ r+d := by
    have hm := mem_ball.mp hy
    rw [dist_eq_norm_sub] at hm
    linarith only [norm_le_norm_sub_add y x,hm,hx]
  refine Complex.norm_fderiv_le_div_of_mapsTo_ball
    (fun y hy => (h.analytic _ (he y hy)).differentiableAt.differentiableWithinAt)
    (fun y hy => ?_) hd
  rw [mem_closedBall, dist_eq_norm_sub, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h.bound _ (he _ hy))
    (h.bound _ (hx.trans (le_add_of_nonneg_right hd.le))))

theorem shrink [CompleteSpace F] : Disk (fderiv ℂ f) r (2*M/d) :=
  ⟨div_nonneg (mul_nonneg zero_le_two h.nonneg) hd.le,
    fun _ hx => (h.analytic _ (hx.trans (le_add_of_nonneg_right hd.le))).fderiv,
    fun _ hx => h.estimate hd hx⟩

theorem lipschitz {x y : E} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖f x - f y‖ ≤ 2*M/d * ‖x-y‖ := by
  have hb (v : E) : v ∈ closedBall (0 : E) r ↔ ‖v‖ ≤ r := by simp
  exact (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
    (fun v hv => (h.analytic v (((hb v).mp hv).trans
      (le_add_of_nonneg_right hd.le))).differentiableAt)
    (fun v hv => h.estimate hd ((hb v).mp hv)) ((hb y).mpr hy) ((hb x).mpr hx)

end Disk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Cauchy
