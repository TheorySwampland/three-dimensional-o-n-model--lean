module

public import UniqueCFT.Analysis.Modular.Periodic.StripLine
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Piecewise

/-! A positive-frequency coefficient vanishing on a nonempty
open interval vanishes throughout its closed half-plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing

open Filter Set Complex UniqueCFT.Modular
open scoped Topology

theorem edge_zero {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F {z | 0 < z.im})
    (hc : ContinuousOn F {z | 0 ≤ z.im}) {D : Set ℝ} (ho : IsOpen D) (hv : Convex ℝ D)
    (hn : D.Nonempty) (h : ∀ t ∈ D, F t = 0) {z : ℂ} (hz : 0 ≤ z.im) : F z = 0 := by
  let A : Set ℂ := {w | 0 < w.im}
  let U := A ∪ re ⁻¹' D
  let G (w : ℂ) := if 0 ≤ w.im then F w else 0
  have hA : IsOpen A := isOpen_lt continuous_const continuous_im
  have hU : IsOpen U := hA.union (ho.preimage continuous_re)
  have hC : ContinuousOn G U := by
    apply ContinuousOn.if
    · intro w hw
      have he : 0 = w.im := frontier_le_subset_eq continuous_const continuous_im hw.2
      have hw' : w.re ∈ D := hw.1.resolve_left (not_lt.mpr he.ge)
      have hr := re_add_im w
      rw [← he,ofReal_zero,zero_mul,add_zero] at hr
      exact hr ▸ h w.re hw'
    · apply hc.mono
      exact fun _ hw => (isClosed_le continuous_const continuous_im).closure_subset hw.2
    · exact continuousOn_const
  have hG : DifferentiableOn ℂ G U := by
    refine differentiableOn_of_horizontal (a := 0) hU hC ?_
    intro w _ hw
    rcases lt_or_gt_of_ne hw with hh | hh
    · refine (differentiableAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds hh)]
        with q hq using ite_eq_right (not_le.mpr hq)
    · refine (hd.differentiableAt (hA.mem_nhds hh)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds hh)]
        with q hq using ite_eq_left hq.le
  obtain ⟨a,ha⟩ := hn
  have hconn : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected.union
    ((a:ℂ)+I) (by change 0 < ((a:ℂ)+I).im; simp) (by simp [ha]) (hv.linear_preimage reCLM.toLinearMap).isPreconnected
  have hb : (a:ℂ)-I ∈ U := Or.inr (by simp [ha])
  have he : EqOn G (fun _ => 0) U := by
    refine (hG.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const hconn hb ?_
    have him : ((a:ℂ)-I).im < 0 := by simp
    filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds him)]
      with q hq using ite_eq_right (not_le.mpr hq)
  let p (r : ℝ) := z + r * I
  have hp : Tendsto p (𝓝[>] 0) (𝓝 z) := by
    simpa only [p,ofReal_zero,zero_mul,add_zero] using
      (show Continuous p by unfold p; fun_prop).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have hm : ∀ᶠ r in 𝓝[>] 0, p r ∈ A := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < (p r).im
    simpa [p] using add_pos_of_nonneg_of_pos hz (show 0 < r from hr)
  refine tendsto_nhds_unique ((hc z hz).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hp,hm.mono (fun r h' => (show 0 < (p r).im from h').le)⟩))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [hm] with r hr
  exact ((ite_eq_left (show 0 < (p r).im from hr).le : G (p r) = F (p r)).symm.trans (he (Or.inl hr))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing
