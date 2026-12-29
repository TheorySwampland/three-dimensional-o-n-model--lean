module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Evaluation of a decaying bounded function on the upper half-plane at
the imaginary unit by its real boundary values. The boundary measure is
the uniform measure of the circle in the conformal coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local

open Filter MeasureTheory Complex Metric Set
open scoped Topology Real

def chart (z : ℂ) : ℂ := I * (1+z) / (1-z)

theorem chart_im (z : ℂ) : (chart z).im = (1 - ‖z‖^2) / normSq (1-z) := by
  simp only [chart,div_im,mul_re,mul_im,add_re,add_im,sub_re,sub_im,one_re,one_im,
    I_re,I_im,← normSq_eq_norm_sq,← sub_div]
  congr 1
  rw [normSq_apply]
  ring

/-- The real boundary point at the angle θ. -/
def height (θ : ℝ) : ℝ := (chart (circleMap 0 1 θ)).re

theorem chart_circle (θ : ℝ) : chart (circleMap 0 1 θ) = (height θ : ℂ) := by
  have hz : ‖circleMap 0 1 θ‖ = 1 := by simp
  exact Complex.ext rfl (by rw [chart_im,hz]; simp)

theorem height_reflect (θ : ℝ) : height (2*π-θ) = -height θ := by
  have hc : circleMap 0 1 (2*π-θ) = (starRingEnd ℂ) (circleMap 0 1 θ) := by
    simp only [circleMap,zero_add,ofReal_one,one_mul]
    rw [← exp_conj,map_mul,conj_ofReal,conj_I,ofReal_sub,sub_mul,exp_sub,ofReal_mul,ofReal_ofNat,
      exp_two_pi_mul_I,mul_neg,exp_neg,one_div]
  have hd : chart ((starRingEnd ℂ) (circleMap 0 1 θ)) =
      -(starRingEnd ℂ) (chart (circleMap 0 1 θ)) := by
    simp only [chart,map_div₀,map_mul,map_add,map_sub,map_one,conj_I]
    ring
  rw [height,hc,hd,neg_re,conj_re,height]

theorem measurable_height : Measurable height := by
  have : Measurable (circleMap 0 1) := (continuous_circleMap 0 1).measurable
  unfold height chart
  fun_prop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {F : ℂ → E}

private theorem inside {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) : 0 ≤ (chart z).im := by
  have hn : ‖z‖ ≤ 1 := by simpa using mem_closedBall.mp hz
  rw [chart_im]
  exact div_nonneg (sub_nonneg.mpr (by nlinarith [norm_nonneg z])) (normSq_nonneg _)

private theorem chart_diff {z : ℂ} (hz : z ≠ 1) : DifferentiableAt ℂ chart z :=
  ((differentiableAt_const _).mul ((differentiableAt_const _).add differentiableAt_id)).div
    ((differentiableAt_const _).sub differentiableAt_id) (sub_ne_zero.mpr hz.symm)

private theorem chart_far : Tendsto (fun z => ‖chart z‖) (𝓝[≠] 1) atTop := by
  have h₁ : Tendsto (fun z : ℂ => ‖I * (1+z)‖) (𝓝[≠] 1) (𝓝 2) := by
    have hc : Continuous fun z : ℂ => ‖I * (1+z)‖ := by fun_prop
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := {(1:ℂ)}ᶜ))
    rwa [show ‖I * (1+(1:ℂ))‖ = 2 by rw [norm_mul,norm_I,one_mul,one_add_one_eq_two]; simp] at this
  have h₂ : Tendsto (fun z : ℂ => ‖1-z‖⁻¹) (𝓝[≠] 1) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩)
    · have hc : Continuous fun z : ℂ => ‖1-z‖ := by fun_prop
      simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := {(1:ℂ)}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz))
  refine (h₁.pos_mul_atTop two_pos h₂).congr fun z => ?_
  rw [chart,norm_div,div_eq_mul_inv]

/-- A holomorphic function on the upper half-plane, continuous up to
the boundary and vanishing at infinity. -/
structure Decays (F : ℂ → E) : Prop where
  hol : DifferentiableOn ℂ F {z : ℂ | 0 < z.im}
  cont : ContinuousOn F {z : ℂ | 0 ≤ z.im}
  zero : ∀ ε > (0:ℝ), ∃ R : ℝ, ∀ z : ℂ, 0 ≤ z.im → R ≤ ‖z‖ → ‖F z‖ ≤ ε

private def pulled (F : ℂ → E) (z : ℂ) : E := open Classical in if z = 1 then 0 else F (chart z)

omit [CompleteSpace E] in
private theorem pulled_disk (h : Decays F) : DiffContOnCl ℂ (pulled F) (ball 0 1) := by
  have hn {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : z ≠ 1 := by
    rintro rfl
    simp at hz
  have hev {z : ℂ} (hz : z ≠ 1) : pulled F =ᶠ[𝓝 z] fun w => F (chart w) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact ite_eq_right hw
  constructor
  · intro z hz
    have hi : 0 < (chart z).im := by
      have hm : ‖z‖ < 1 := by simpa using mem_ball.mp hz
      rw [chart_im]
      exact div_pos (by nlinarith [norm_nonneg z]) (normSq_pos.mpr (sub_ne_zero.mpr (hn hz).symm))
    have hd := (h.hol.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds hi)).comp z
      (chart_diff (hn hz))
    exact (hd.congr_of_eventuallyEq (hev (hn hz))).differentiableWithinAt
  rw [closure_ball _ one_ne_zero]
  intro z hz
  by_cases he : z = 1
  · subst he
    have h₁ : pulled F 1 = 0 := ite_eq_left rfl
    rw [ContinuousWithinAt,h₁]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨R,hR⟩ := h.zero (ε/2) (half_pos hε)
    have hf : ∀ᶠ w in 𝓝[≠] (1:ℂ), R ≤ ‖chart w‖ := chart_far.eventually_ge_atTop R
    rw [eventually_nhdsWithin_iff] at hf ⊢
    filter_upwards [hf] with w hw hw'
    rw [dist_zero_right]
    by_cases h' : w = 1
    · rw [h',h₁,norm_zero]
      exact hε
    rw [pulled,ite_eq_right h']
    exact (hR _ (inside hw') (hw h')).trans_lt (half_lt_self hε)
  have hc := (h.cont _ (inside hz)).comp (chart_diff he).continuousAt.continuousWithinAt
    fun _ hw => inside hw
  exact hc.congr_of_eventuallyEq ((hev he).filter_mono nhdsWithin_le_nhds) (ite_eq_right he)

omit [CompleteSpace E] [NormedSpace ℂ E] in
private theorem pulled_ae : ∀ᵐ θ ∂volume.restrict (Ioc 0 (2*π)),
    pulled F (circleMap 0 1 θ) = F (height θ) := by
  have hz : ∀ᵐ θ ∂volume.restrict (Ioc 0 (2*π)), θ ≠ 2*π :=
    ae_restrict_of_ae (Measure.ae_ne volume _)
  filter_upwards [hz,ae_restrict_mem measurableSet_Ioc] with θ hθ hm
  have hn : circleMap 0 1 θ ≠ 1 := by
    intro he
    have h₀ : circleMap 0 1 (2*π) = 1 := by simp [circleMap]
    exact hθ (injOn_circleMap_of_abs_sub_le (c := 0) one_ne_zero (a := 0) (b := 2*π)
      (by rw [zero_sub,abs_neg,abs_of_pos Real.two_pi_pos])
      (by rwa [uIoc_of_le Real.two_pi_pos.le])
      (by rw [uIoc_of_le Real.two_pi_pos.le]; exact ⟨Real.two_pi_pos,le_rfl⟩) (he.trans h₀.symm))
  rw [pulled,ite_eq_right hn,chart_circle]

omit [CompleteSpace E] in
theorem Decays.integrable (h : Decays F) :
    Integrable (fun θ => F (height θ)) (volume.restrict (Ioc 0 (2*π))) := by
  have hc := (pulled_disk h).continuousOn
  rw [closure_ball _ one_ne_zero] at hc
  have hh : Continuous fun θ => pulled F (circleMap 0 1 θ) :=
    hc.comp_continuous (continuous_circleMap _ _) (circleMap_mem_closedBall _ zero_le_one)
  exact ((hh.integrableOn_Icc (a := 0) (b := 2*π)).mono_set Ioc_subset_Icc_self).congr pulled_ae

theorem Decays.evaluate (h : Decays F) :
    F I = (2*π)⁻¹ • ∫ θ in Ioc 0 (2*π), F (height θ) := by
  have hd : DiffContOnCl ℂ (pulled F) (ball 0 |(1:ℝ)|) := by
    rw [abs_one]
    exact pulled_disk h
  have hmean := hd.circleAverage
  rw [Real.circleAverage,intervalIntegral.integral_of_le (by positivity),integral_congr_ae pulled_ae] at hmean
  refine Eq.trans ?_ hmean.symm
  simp [pulled,chart]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local
end
