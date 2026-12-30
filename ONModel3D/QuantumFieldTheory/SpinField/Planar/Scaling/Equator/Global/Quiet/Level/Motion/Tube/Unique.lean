module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Tube.Vector
import OSReconstruction.SCV.SeparatelyAnalytic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic.Linarith

/-! Uniqueness from either the real edge or the Euclidean line of the
rapidity band. At the edge a vanishing scalar difference is continued
by zero through the real axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Tube

open Complex MeasureTheory Filter Set
open UniqueCFT.Modular.Bisognano (Flat partialAt Amplitude)
open scoped ContDiff Topology
open scoped Real

theorem middle_convex : Convex ℝ middle :=
  (convex_halfSpace_re_lt 0).inter ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt π))

theorem middle_subset : middle ⊆ band := fun _ hz => ⟨hz.1.le,hz.2.1.le,hz.2.2.le⟩

def centre (r : ℝ) : ℂ := r + (π/2:ℝ) * I

theorem centre_mem {r : ℝ} (hr : r < 0) : centre r ∈ middle := by
  change (centre r).re < 0 ∧ 0 < (centre r).im ∧ (centre r).im < π
  simpa [centre] using And.intro hr (And.intro Real.pi_div_two_pos (half_lt_self Real.pi_pos))

theorem zero_mem : (0:ℂ) ∈ band := by simp [band,Real.pi_pos.le]

theorem zero_closure : (0:ℂ) ∈ closure middle := by
  let f (r : ℝ) : ℂ := -(r:ℂ) + r * I
  have hf : Continuous f := by unfold f; fun_prop
  have h : MapsTo f (Ioo 0 π) middle := by
    intro r hr
    change (f r).re < 0 ∧ 0 < (f r).im ∧ (f r).im < π
    simpa [f] using And.intro hr.1 hr
  have ht : (0:ℝ) ∈ closure (Ioo 0 π) := by rw [closure_Ioo Real.pi_pos.ne]; exact ⟨le_rfl,Real.pi_pos.le⟩
  simpa [f] using h.closure hf ht

private theorem scalar_bottom {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F middle)
    (hc : ContinuousOn F band) (h : ∀ r : ℝ, r < 0 → F r = 0) : EqOn F 0 middle := by
  let D := {z : ℂ | z.re < 0 ∧ z.im < π}
  have ho : IsOpen D := (isOpen_lt continuous_re continuous_const).inter
    (isOpen_lt continuous_im continuous_const)
  have hv : Convex ℝ D := (convex_halfSpace_re_lt 0).inter (convex_halfSpace_im_lt π)
  let g (z : ℂ) := if 0 ≤ z.im then F z else 0
  have hg : ContinuousOn g D := by
    refine ContinuousOn.if (f := F) (g := fun _ => 0) (p := fun z => 0 ≤ z.im)
      (fun z hz => ?_) (hc.mono ?_) continuousOn_const
    · have he : 0 = z.im := frontier_le_subset_eq continuous_const continuous_im hz.2
      have hz' : (z.re : ℂ) = z := Complex.ext rfl he
      exact hz' ▸ h _ hz.1.1
    · rintro z ⟨h₁,h₂⟩
      rw [(isClosed_le continuous_const continuous_im).closure_eq] at h₂
      exact ⟨h₁.1.le,h₂,h₁.2.le⟩
  have ha : DifferentiableOn ℂ g D := by
    refine differentiableOn_of_continuous_off_real_1d ho g hg (fun z hz => ?_)
    rcases (show z.im ≠ 0 from hz.2).lt_or_gt with hneg|hpos
    · apply DifferentiableAt.differentiableWithinAt
      refine (differentiableAt_const (c := (0:ℂ)) (𝕜 := ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds hneg)] with w hw
      exact ite_eq_right (not_le.mpr hw)
    · have hz' : z ∈ middle := ⟨hz.1.1,hpos,hz.1.2⟩
      refine ((hd.differentiableAt (middle_open.mem_nhds hz')).congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds hpos)] with w hw
      exact ite_eq_left (le_of_lt hw)
  let y : ℂ := ⟨-1,-1⟩
  have hy : y ∈ D := ⟨by norm_num [y],by change (-1:ℝ) < π; linarith only [Real.pi_pos]⟩
  have he : g =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds
      (show y.im < 0 by norm_num [y])] with z hz
    exact ite_eq_right (not_le.mpr hz)
  have hh := (ha.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hv.isPreconnected hy he
  intro z hz
  exact (ite_eq_left hz.2.1.le (t := F z) (e := 0)).symm.trans (hh ⟨hz.1,hz.2.2⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}

theorem unique_bottom (hd : DifferentiableOn ℂ F middle) (hc : ContinuousOn F band)
    (hd' : DifferentiableOn ℂ G middle) (hc' : ContinuousOn G band)
    (h : ∀ r : ℝ, r < 0 → F r = G r) : EqOn F G middle := by
  intro z hz
  apply sub_eq_zero.mp
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ)
  intro φ
  exact scalar_bottom (φ.differentiable.comp_differentiableOn (hd.sub hd'))
    (φ.continuous.comp_continuousOn (hc.sub hc')) (fun r hr => by
      simp only [Function.comp_apply,Pi.sub_apply,h r hr,sub_self,map_zero]) hz

theorem unique_centre [CompleteSpace E] (hd : DifferentiableOn ℂ F middle) (hc : ContinuousOn F band)
    (hd' : DifferentiableOn ℂ G middle) (hc' : ContinuousOn G band)
    (h : ∀ r : ℝ, r < 0 → F (centre r) = G (centre r)) : F 0 = G 0 := by
  have ht : Tendsto centre (𝓝[<] (-1:ℝ)) (𝓝[≠] (centre (-1))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(show Continuous centre by unfold centre; fun_prop).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact fun he => (show r < -1 from hr).ne (ofReal_injective (add_right_cancel he))
  have he : EqOn F G middle := (hd.analyticOnNhd middle_open).eqOn_of_preconnected_of_frequently_eq
    (hd'.analyticOnNhd middle_open) middle_convex.isPreconnected (centre_mem (by norm_num : (-1:ℝ) < 0))
    (ht.frequently (Eventually.frequently (by
      filter_upwards [self_mem_nhdsWithin] with r hr using h r (lt_trans hr (by norm_num)))))
  have hsub : middle ⊆ band ∩ closure middle := subset_inter middle_subset subset_closure
  exact he.of_subset_closure (hc.mono inter_subset_left) (hc'.mono inter_subset_left)
    hsub inter_subset_right ⟨zero_mem,zero_closure⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Tube
