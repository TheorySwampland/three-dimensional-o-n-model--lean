module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Approx
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! # Linear growth of the Lipschitz constants for the truncated transfer probes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Filter Complex Metric Set
open scoped Topology

def slope : ℝ := 2*((mass+1)*Real.exp 3) + 24*(mass+1)

theorem slope_pos : 0 < slope := by
  have hp := mass_pos
  unfold slope
  positivity

theorem test_deriv (odd : Bool) (m : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) (4/3)) :
    ‖deriv (test odd m).eval (x:ℂ)‖ ≤ slope*(m+1) := by
  have near {z : ℂ} (hz : ‖z-x‖ ≤ 1/4) : ‖z-1‖ ≤ 5/4 := by
    have hd := dist_triangle z (x:ℂ) 1
    simp only [dist_eq_norm] at hd
    refine hd.trans ?_
    linarith only [real_near hx,hz]
  have sub : ball (x:ℂ) (1/4) ⊆ ball 1 (3/2) := fun z hz =>
    mem_ball_iff_norm.mpr ((near (mem_ball_iff_norm.mp hz).le).trans_lt (by norm_num))
  have hreg := (window_regular odd m).mono sub
  have hdiff := (test odd m).differentiable
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/4)
    (hdiff.diffContOnCl.sub hreg)
    (fun z hz => test_error odd m (near (mem_sphere_iff_norm.mp hz).le))
  rw [deriv_sub (hdiff _) (hreg.differentiableAt isOpen_ball
    (mem_ball_self (by norm_num)))] at h
  have hp := mass_pos
  have hl := mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 6*(mass+1))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg m)))
  refine (norm_le_norm_sub_add _ (deriv (window odd m) (x:ℂ))).trans ?_
  unfold slope
  linarith only [h,hl,window_deriv odd m hx.1,
    show 0 < (mass+1)*Real.exp 3 by positivity,
    show 0 ≤ (mass+1)*m by positivity]

theorem test_lipschitz (odd : Bool) (m : ℕ) {x y : ℝ}
    (hx : x ∈ Icc (0:ℝ) (4/3)) (hy : y ∈ Icc (0:ℝ) (4/3)) :
    ‖(test odd m).eval (x:ℂ) - (test odd m).eval (y:ℂ)‖ ≤ slope*(m+1)*|x-y| := by
  have hc := (convex_Icc (𝕜 := ℝ) (0:ℝ) (4/3)).linear_image ofRealCLM.toLinearMap
  have hd (z : ℂ) (hz : z ∈ ofRealCLM.toLinearMap '' Icc (0:ℝ) (4/3)) :
      ‖deriv (test odd m).eval z‖ ≤ slope*(m+1) := by
    obtain ⟨u,hu,rfl⟩ := hz
    exact test_deriv odd m hu
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (test odd m).differentiable z) hd hc
    (show (y:ℂ) ∈ _ from ⟨y,hy,rfl⟩) (show (x:ℂ) ∈ _ from ⟨x,hx,rfl⟩)
  rw [← ofReal_sub,norm_real,Real.norm_eq_abs] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
