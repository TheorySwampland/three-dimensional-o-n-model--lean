module

public import UniqueCFT.Conformal.Domain.Triple
import UniqueCFT.Analysis.Modular.Periodic.StripLine
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Piecewise

/-! Holomorphic gluing across a real interval and uniqueness from its boundary values. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Borchers

open Filter Set Metric Complex UniqueCFT.Diamond.Domain
open scoped Topology

private theorem upper_open : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const continuous_im

private theorem lower_open : IsOpen {z : ℂ | z.im < 0} :=
  isOpen_lt continuous_im continuous_const

private theorem glue_hol {δ : ℝ} {f g : ℂ → ℂ} (hf : UpperBound f 1) (hg : UpperBound g 1)
    (he : ∀ t : ℝ, |t| < δ → f t = g (-(t : ℂ))) :
    DifferentiableOn ℂ (fun z : ℂ => if 0 ≤ z.im then f z else g (-z)) (ball 0 δ) := by
  have hc : ContinuousOn (fun z : ℂ => if 0 ≤ z.im then f z else g (-z)) (ball 0 δ) := by
    apply ContinuousOn.if
    · intro z hz
      have him : 0 = z.im := frontier_le_subset_eq continuous_const continuous_im hz.2
      have hreal : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
      have hz' : ‖z‖ < δ := by simpa only [dist_zero_right] using mem_ball.mp hz.1
      simpa only [hreal] using he z.re ((abs_re_le_norm z).trans_lt hz')
    · apply hf.cont.mono
      intro z hz
      exact (isClosed_le continuous_const continuous_im).closure_subset hz.2
    · apply hg.cont.comp continuous_neg.continuousOn
      intro z hz
      have hclose : closure {w : ℂ | ¬0 ≤ w.im} ⊆ {w : ℂ | w.im ≤ 0} :=
        closure_minimal (fun _ h => (not_le.mp h).le) (isClosed_le continuous_im continuous_const)
      change 0 ≤ (-z).im
      rw [neg_im]
      exact neg_nonneg.mpr (hclose hz.2)
  refine UniqueCFT.Modular.differentiableOn_of_horizontal (a := 0) isOpen_ball hc ?_
  intro z _ hz
  rcases lt_or_gt_of_ne hz with hl | hu
  · have hneg : 0 < (-z).im := by simpa only [neg_im,neg_pos] using hl
    have hd := hg.hol.differentiableAt (upper_open.mem_nhds hneg)
    refine (hd.comp z (differentiableAt_id.neg)).congr_of_eventuallyEq ?_
    filter_upwards [lower_open.mem_nhds hl] with w hw
    exact ite_eq_right (not_le.mpr hw)
  · refine (hf.hol.differentiableAt (upper_open.mem_nhds hu)).congr_of_eventuallyEq ?_
    filter_upwards [upper_open.mem_nhds hu] with w hw
    exact ite_eq_left (le_of_lt hw)

theorem edge {δ : ℝ} (_hδ : 0 < δ) {f g : ℂ → ℂ}
    (hf : UpperBound f 1) (hg : UpperBound g 1)
    (he : ∀ t : ℝ, |t| < δ → f t = g (-(t : ℂ))) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 δ) ∧
      (∀ z ∈ ball 0 δ, ‖F z‖ ≤ 1) ∧ ∀ z ∈ ball 0 δ, 0 ≤ z.im → F z = f z := by
  refine ⟨fun z => if 0 ≤ z.im then f z else g (-z),glue_hol hf hg he,?_,?_⟩
  · intro z _
    change ‖if 0 ≤ z.im then f z else g (-z)‖ ≤ 1
    split_ifs with hz
    · exact hf.bound z hz
    · apply hg.bound
      rw [neg_im]
      exact neg_nonneg.mpr (not_le.mp hz).le
  · intro z _ hz
    exact ite_eq_left hz

private theorem boundary_in_closure :
    {z : ℂ | 0 ≤ z.im} ⊆ closure {z : ℂ | 0 < z.im} := by
  intro z hz
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  refine ⟨z + (ε/2 : ℝ)*I,?_,?_⟩
  · change 0 < (z + (ε/2 : ℝ)*I).im
    rw [add_im,mul_im,ofReal_re,I_im,mul_one,ofReal_im,zero_mul,add_zero]
    exact add_pos_of_nonneg_of_pos hz (half_pos hε)
  · rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_I,mul_one,norm_real,
      Real.norm_eq_abs,abs_of_pos (half_pos hε)]
    exact half_lt_self hε

theorem boundary_zero {δ : ℝ} {f : ℂ → ℂ} (hf : UpperBound f 1) (hδ : 0 < δ)
    (hz : ∀ t : ℝ, |t| ≤ δ → f t = 0) : ∀ z : ℂ, 0 ≤ z.im → f z = 0 := by
  let F (z : ℂ) := if 0 ≤ z.im then f z else 0
  have h0 : UpperBound (fun _ : ℂ => (0 : ℂ)) 1 :=
    ⟨differentiableOn_const _,continuousOn_const,fun _ _ => by simp⟩
  have hd : DifferentiableOn ℂ F (ball 0 δ) :=
    glue_hol hf h0 (fun t ht => hz t ht.le)
  let w : ℂ := (δ/2 : ℝ)*I
  have hw : w ∈ ball 0 δ := by
    rw [mem_ball,dist_zero_right]
    change ‖(δ/2 : ℝ)*I‖ < δ
    rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hw' : -w ∈ ball (0 : ℂ) δ := by
    simpa only [mem_ball,dist_zero_right,norm_neg] using hw
  have hwi : 0 < w.im := by simpa [w] using half_pos hδ
  have hlo : F =ᶠ[𝓝 (-w)] (fun _ => 0) := by
    have hm : (-w).im < 0 := by simpa only [neg_im,neg_lt_zero] using hwi
    filter_upwards [lower_open.mem_nhds hm] with z hz'
    exact ite_eq_right (not_le.mpr hz')
  have hBall : EqOn F (fun _ => 0) (ball 0 δ) :=
    (hd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball _ _).isPreconnected hw' hlo
  have hup : f =ᶠ[𝓝 w] (fun _ => 0) := by
    filter_upwards [isOpen_ball.mem_nhds hw,upper_open.mem_nhds hwi] with z hm hu
    simpa only [F,ite_eq_left (le_of_lt hu)] using hBall hm
  have hUpper : EqOn f (fun _ => 0) {z : ℂ | 0 < z.im} :=
    (hf.hol.analyticOnNhd upper_open).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_halfSpace_gt Complex.imLm.isLinear 0).isPreconnected hwi hup
  have hClosed := hUpper.of_subset_closure hf.cont continuousOn_const
    (show {z : ℂ | 0 < z.im} ⊆ {z : ℂ | 0 ≤ z.im} from fun z hz => (show 0 < z.im from hz).le)
    boundary_in_closure
  exact fun _ h => hClosed h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Borchers
end
