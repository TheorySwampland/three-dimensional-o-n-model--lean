module

public import UniqueCFT.Analysis.Modular.Borchers.Strip
import UniqueCFT.Conformal.Modular.Inclusion.AxisUnique
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The change of variable from translation time to modular time maps the upper
half-plane into the modular strip. The time i maps to the middle of the strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Quarter

open UniqueCFT.Modular
open Complex Filter Set
open scoped Topology Real

def boostTime (z : ℂ) := Complex.log ((1+z)/(1-z))

def boostScale (z : ℂ) := Complex.log (1-z^2)

def mid := (π:ℂ)/2 * I

theorem at_I : boostTime I = mid ∧ boostScale I = (Real.log 2 : ℝ) := by
  have hi : 1-I ≠ 0 := by intro he; have := congrArg im he; simp at this
  have he : (1+I)/(1-I) = I := by rw [div_eq_iff hi,mul_sub,mul_one,I_mul_I,sub_neg_eq_add,add_comm]
  refine ⟨by rw [boostTime,he,log_I,mid],?_⟩
  rw [boostScale,I_sq,sub_neg_eq_add,one_add_one_eq_two,Complex.ofReal_log zero_le_two,Complex.ofReal_ofNat]

theorem at_real {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    boostTime t = (Real.log ((1+t)/(1-t)) : ℝ) ∧ boostScale t = (Real.log (1-t^2) : ℝ) ∧
    ContinuousAt boostTime t ∧ ContinuousAt boostScale t := by
  have hp : 0 < 1+t := by linarith [ht.1]
  have hn : 0 < 1-t := by linarith [ht.2]
  have hz : 0 < 1-t^2 := by nlinarith [mul_pos hp hn]
  have he : 0 < (1+t)/(1-t) := div_pos hp hn
  have hu : ((1+(t:ℂ))/(1-t)) ∈ slitPlane := by
    rw [show (1+(t:ℂ))/(1-t) = ((1+t)/(1-t) : ℝ) by push_cast; rfl,mem_slitPlane_iff]
    exact Or.inl he
  have hv : 1-(t:ℂ)^2 ∈ slitPlane := by
    rw [show 1-(t:ℂ)^2 = (1-t^2 : ℝ) by push_cast; rfl,mem_slitPlane_iff]
    exact Or.inl hz
  have hne : 1-(t:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨?_,?_,?_,?_⟩
  · rw [boostTime,Complex.ofReal_log he.le]
    push_cast
    rfl
  · rw [boostScale,Complex.ofReal_log hz.le]
    push_cast
    rfl
  · exact ((continuousAt_const.add continuousAt_id).div
      (continuousAt_const.sub continuousAt_id) hne).clog hu
  · exact (continuousAt_const.sub (continuousAt_id.pow 2)).clog hv

private theorem nonzero {z : ℂ} (hz : 0 < z.im) : 1-z ≠ 0 := by
  intro he
  rw [← sub_eq_zero.mp he,one_im] at hz
  exact hz.false

private theorem ratio_pos {z : ℂ} (hz : 0 < z.im) : 0 < ((1+z)/(1-z)).im := by
  rw [div_im,add_im,add_re,sub_im,sub_re,one_re,one_im,← sub_div]
  apply div_pos _ (normSq_pos.mpr (nonzero hz))
  nlinarith

theorem time_mem {z : ℂ} (hz : 0 < z.im) : boostTime z ∈ Borchers.interior := by
  have hi := ratio_pos hz
  change 0 < (boostTime z).im ∧ (boostTime z).im < π
  rw [boostTime,log_im]
  refine ⟨lt_of_le_of_ne (arg_nonneg_iff.mpr hi.le) fun he => ?_,arg_lt_pi_iff.mpr (Or.inr hi.ne')⟩
  have hu := norm_mul_sin_arg ((1+z)/(1-z))
  rw [← he,Real.sin_zero,mul_zero] at hu
  exact hi.ne hu

theorem time_hol : DifferentiableOn ℂ boostTime {z : ℂ | 0 < z.im} := by
  refine DifferentiableOn.clog ?_ fun z hz => mem_slitPlane_iff.mpr (Or.inr (ratio_pos hz).ne')
  exact (differentiableOn_const _).add differentiableOn_id |>.div
    ((differentiableOn_const _).sub differentiableOn_id) (fun _ => nonzero)

theorem scale_hol : DifferentiableOn ℂ boostScale {z : ℂ | 0 < z.im} := by
  refine DifferentiableOn.clog (by fun_prop) fun z hz => mem_slitPlane_iff.mpr ?_
  by_cases h : z.re = 0
  · left
    rw [sub_re,one_re,pow_two,mul_re,h]
    nlinarith [sq_nonneg z.im]
  · right
    rw [sub_im,one_im,pow_two,mul_im,zero_sub,neg_ne_zero,mul_comm z.im,← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero h hz.ne')

theorem unique {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hg : DifferentiableOn ℂ g {z : ℂ | 0 < z.im})
    (hc : ∀ t : ℝ, t ∈ Ioo (-1:ℝ) 1 → ContinuousWithinAt f {z : ℂ | 0 ≤ z.im} t)
    (hd : ∀ t : ℝ, t ∈ Ioo (-1:ℝ) 1 → ContinuousWithinAt g {z : ℂ | 0 ≤ z.im} t)
    (he : ∀ t : ℝ, t ∈ Ioo (-1:ℝ) 1 → f t = g t) : f I = g I := by
  have hh t ht := (hc t ht).sub (hd t ht)
  have hu := SCV.uniqueness_of_boundary_zero_on_interval (-1) 1 (by norm_num) (hf.sub hg)
    (fun x h₁ h₂ => sub_eq_zero.mpr (he x ⟨h₁,h₂⟩))
    (fun x h₁ h₂ => (hh x ⟨h₁,h₂⟩).mono (fun w hy => (show 0 < w.im from hy).le))
    (fun x h₁ h₂ => (hh x ⟨h₁,h₂⟩).mono (fun w hy => (show w.im = 0 from hy).ge))
  let w := ((1/2:ℝ) : ℂ) * I
  have hm : w ∈ Metric.ball (((-1+1)/2:ℝ) : ℂ) ((1- -1)/2) := by
    rw [Metric.mem_ball, Complex.dist_eq]
    norm_num [w,norm_mul]
  have hw : w ∈ EOW.UpperHalfPlane := by change 0 < w.im; norm_num [w]
  have h₀ : f - g =ᶠ[𝓝 w] (fun _ => 0) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hm,EOW.upperHalfPlane_isOpen.mem_nhds hw]
      with z hz hv using hu z hz hv
  have hp : IsPreconnected EOW.UpperHalfPlane :=
    (convex_halfSpace_gt Complex.imCLM.isLinear 0).isPreconnected
  exact sub_eq_zero.mp (((hf.sub hg).analyticOnNhd EOW.upperHalfPlane_isOpen).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hp hw h₀ (show I ∈ EOW.UpperHalfPlane from show 0 < I.im by simp))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Quarter
end
