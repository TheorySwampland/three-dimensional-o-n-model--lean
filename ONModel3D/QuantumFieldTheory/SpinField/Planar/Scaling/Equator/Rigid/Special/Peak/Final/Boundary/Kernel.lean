module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Band.Allowance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform Lipschitz constant in the spatial argument
of the recentered sensor. Only a fixed compact set is needed
for the differentiated profiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Boundary

variable {t s r u v h : ℝ} {q z x y : Point 2}

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Equator.Quiet.Profile (gain codim)
open Source.Insertion (driveTest Curve point_bounded)

variable {F : Frame} {w : Window}

variable {E B J K D₀ E₀ M n : ℝ} {L a : Point 2 → ℝ} {p : Band.Chart}

open Metric

def Controlled (K : ℝ) :=
  ∀ q : Point 2, ‖q‖ ≤ 1/100 → Single.Test K (localKernel q)

set_option maxHeartbeats 600000 in
theorem controlled : ∃ K ≥ (1:ℝ), Controlled K := by
  let S := closedBall (0:Point 2) (1/100) ×ˢ closedBall (0:Point 2) 16
  let g := Function.uncurry localKernel
  have hs : IsCompact S := (isCompact_closedBall ..).prod (isCompact_closedBall ..)
  have hc : Convex ℝ S := (convex_closedBall ..).prod (convex_closedBall ..)
  have hd : ContDiffOn ℝ 1 g S := fun p hp =>
    (localKernel_smooth (q := p.1) (by simpa only [mem_closedBall,
      dist_zero_right] using hp.1) p.2).contDiffWithinAt
  obtain ⟨C,hc'⟩ := hd.exists_lipschitzOnWith one_ne_zero hc hs
  obtain ⟨B,hb⟩ := hs.exists_bound_of_continuousOn hd.continuousOn
  let K := max 1 (max (2*B) (C:ℝ))
  have hk : 1 ≤ K := le_max_left ..
  have hi : 2*B ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hp : (C:ℝ) ≤ K := (le_max_right ..).trans (le_max_right ..)
  refine ⟨K,hk,fun q hq => ?_⟩
  have hv (z : Point 2) (hz : ‖z‖ ≤ 16) : (q,z) ∈ S :=
    ⟨mem_closedBall.mpr (by rwa [dist_zero_right]),mem_closedBall.mpr (by rwa [dist_zero_right])⟩
  have h₀ := (norm_nonneg _).trans (hb _ (hv 0 (by norm_num)))
  have he (z : Point 2) : |localKernel q z| ≤ B := by
    by_cases hz : 12 ≤ ‖z‖
    · rw [localKernel_large _ hz,abs_zero]
      exact h₀
    exact (Real.norm_eq_abs (localKernel q z)).ge.trans (hb (q,z) (hv z (by linarith only [hz])))
  refine ⟨continuous_iff_continuousAt.mpr (fun z =>
    ContinuousAt.comp (f := fun x => (q,x)) (g := Function.uncurry localKernel) (x := z) (localKernel_smooth hq z).continuousAt
      (continuous_const.prodMk continuous_id).continuousAt),
    fun z => (he z).trans (by linarith only [hi,h₀]),fun x y => ?_⟩
  by_cases hxy : 1 ≤ ‖x-y‖
  · exact (abs_sub _ _).trans ((add_le_add (he x) (he y)).trans
      ((by linarith only [hi] : B+B ≤ K).trans
        (le_mul_of_one_le_right (zero_le_one.trans hk) hxy)))
  have hm (x y : Point 2) (hx : 16 < ‖x‖) (hy : ‖x-y‖ < 1) : 12 ≤ ‖y‖ := by
    have hl := norm_le_norm_add_norm_sub y x
    rw [norm_sub_rev] at hl
    linarith only [hl,hx,hy]
  by_cases hu : ‖x‖ ≤ 16 ∧ ‖y‖ ≤ 16
  · have h := hc'.dist_le_mul _ (hv _ hu.1) _ (hv _ hu.2)
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm,dist_eq_norm] at h
    exact (Real.norm_eq_abs _).ge.trans (h.trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _)))
  push Not at hu
  have hx : 12 ≤ ‖x‖ := by
    by_contra! hz
    exact hz.not_ge (hm y x (hu (by linarith only [hz])) (by rw [norm_sub_rev]; exact lt_of_not_ge hxy))
  have hy : 12 ≤ ‖y‖ := by
    by_contra! hz
    exact hz.not_ge (hm x y (lt_of_not_ge fun h => hz.not_ge
      (by linarith only [hu h])) (lt_of_not_ge hxy))
  rw [localKernel_large q hx,localKernel_large q hy,sub_zero,abs_zero]
  exact mul_nonneg (zero_le_one.trans hk) (norm_nonneg _)

end Boundary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
