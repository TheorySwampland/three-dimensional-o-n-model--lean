module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single Lipschitz constant controls the fields seen by both
endpoints on either chart. No bound on the total source mass is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Motion (LengthPair Carries)
open scoped Topology
open scoped Classical

open Metric
open Equator.Quiet.Profile.Insertion (cut cut_one cut_mem)
open scoped ContDiff

theorem window_dist {L : ℝ} {p : Point 2} (hl : 1 ≤ L) (hp : radius p ≤ 2)
    (y z : Point 2) : dist (window L p y) (window L p z) ≤ 2 * dist y z := by
  have hi : quadratic p ≤ 1 := by
    unfold quadratic
    linarith only [pow_le_pow_left₀ (show 0 ≤ radius p from sqrt_nonneg _) hp 2]
  rw [window,window,dist_sub_right,dist_eq_norm,← smul_sub,← smul_sub,norm_smul,norm_smul,
    Real.norm_of_nonneg (add_nonneg zero_le_one (quadratic_nonneg _)),
    Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hl)),← dist_eq_norm]
  exact mul_le_mul (by linarith only [hi])
    (mul_le_of_le_one_left dist_nonneg (inv_le_one_of_one_le₀ hl))
    (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hl)) dist_nonneg) (by norm_num)

theorem window_lipschitz (d : ℝ) :
    ∃ C ≥ (1:ℝ), ∀ L ≥ (1:ℝ), ∀ p : Point 2, radius p ≤ 2 →
      ∀ y z : Point 2, ‖y‖ ≤ 5*L → ‖z‖ ≤ 5*L →
        |density d L p y - density d L p z| ≤ C*dist y z := by
  let f (x : Point 2 × Point 2) := exp (-d * (Motion.base x.2 - Motion.base x.1))
  have hc : ContDiff ℝ 1 Motion.base := Optics.smooth (by
    rw [Motion.Round,sub_self]; exact Motion.SmoothTest.const 0)
  have he : ContDiff ℝ 1 f :=
    (contDiff_const.mul ((hc.comp contDiff_snd).sub (hc.comp contDiff_fst))).exp
  obtain ⟨K,hK⟩ := he.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : Point 2 × Point 2) 12) (isCompact_closedBall _ _)
  refine ⟨max 1 (K*2),le_max_left ..,?_⟩
  intro L hl p hp y z hy hz
  have hm (x : Point 2) (hx : ‖x‖ ≤ 5*L) :
      (p,window L p x) ∈ closedBall (0:Point 2 × Point 2) 12 := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le (((Collision.norm_le_radius p).trans hp).trans (by norm_num))
      (window_bound hl hp hx)
  have hv := hK.dist_le_mul _ (hm y hy) _ (hm z hz)
  rw [Real.dist_eq,Prod.dist_eq,dist_self,max_eq_right dist_nonneg] at hv
  rw [density,Optics.intensity,Optics.intensity,log_eq,log_eq]
  refine hv.trans ((mul_le_mul_of_nonneg_left (window_dist hl hp y z) K.coe_nonneg).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
