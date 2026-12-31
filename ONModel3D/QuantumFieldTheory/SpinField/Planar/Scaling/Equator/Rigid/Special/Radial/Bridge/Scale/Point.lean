module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.Scale.Moment
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.Positivity

/-! Identify the radial moment at zero from the local derivative
of the quadratic time charge. This only uses differentiability of a
representative near the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Scale

open Filter Set MeasureTheory Passage
open scoped ContDiff Topology InnerProductSpace

variable {q : ℝ} {w : Passage.Current}

variable {P : ℝ → ℂ} {f : ℝ → ℝ}

private theorem parts (hP : ContDiff ℝ 1 P) (hf : ContDiff ℝ ∞ f)
    (cf : HasCompactSupport f) :
    (∫ t, f t • deriv P t) = -(∫ t, deriv f t • P t) := by
  have hp := (contDiff_one_iff_deriv.mp hP).2
  have hd := (contDiff_one_iff_deriv.mp (hf.of_le (by simp))).2
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (v := (1:ℝ)) (f := f) (g := P)
    ((hd.smul hP.continuous).integrable_of_hasCompactSupport cf.deriv.smul_right)
    ((hf.continuous.smul hp).integrable_of_hasCompactSupport cf.smul_right)
    ((hf.continuous.smul hP.continuous).integrable_of_hasCompactSupport cf.smul_right)
    (fun t _ => hf.differentiable (by simp) t) (fun t _ => hP.differentiable one_ne_zero t)

private theorem integrates (hq : 0 < q) (hd : Remote q w) (hw : ∀ k, Continuous (w k))
    (hg : ∀ φ, test (gradient φ) w = 0) (hP : ContDiff ℝ 1 P) (hf : ContDiff ℝ ∞ f)
    (cf : HasCompactSupport f) (hs : ∀ t ∈ tsupport f, mass q w t = P t ∧ |t| ≤ q/4) :
    (∫ t, f t • ((2:ℝ) • moment q w t - deriv P t)) = 0 := by
  have hm := continuous_moment hq hw
  have hp := (contDiff_one_iff_deriv.mp hP).2
  have hz := weak hq hd hw hg hf cf fun t ht => (hs t (subset_tsupport _ ht)).2
  have hi : Integrable (fun t => deriv f t • P t) :=
    (((contDiff_one_iff_deriv.mp (hf.of_le (by simp))).2).smul hP.continuous)
      |>.integrable_of_hasCompactSupport cf.deriv.smul_right
  have hj : Integrable (fun t => f t • (2:ℝ) • moment q w t) :=
    (hf.continuous.smul (hm.const_smul (2:ℝ))).integrable_of_hasCompactSupport cf.smul_right
  have hk : Integrable (fun t => f t • deriv P t) :=
    (hf.continuous.smul hp).integrable_of_hasCompactSupport cf.smul_right
  simp only [smul_sub]
  rw [integral_sub hj hk,parts hP hf cf,sub_neg_eq_add,add_comm,← integral_add hi hj]
  refine Eq.trans (integral_congr_ae (.of_forall fun t => ?_)) hz
  dsimp only
  rw [smul_comm (f t) (2:ℝ),smul_smul]
  by_cases ht : t ∈ tsupport f
  · rw [(hs t ht).1]
  rw [deriv_of_notMem_tsupport ht,zero_smul,zero_smul]

theorem moment_at_zero (hq : 0 < q) (hd : Remote q w) (hw : ∀ k, Continuous (w k))
    (hg : ∀ φ, test (gradient φ) w = 0) (hP : ContDiff ℝ 1 P)
    (he : mass q w =ᶠ[𝓝 (0:ℝ)] P) :
    (2:ℝ) • moment q w 0 = deriv P 0 := by
  let F := fun t => (2:ℝ) • moment q w t - deriv P t
  have hc : Continuous F := ((continuous_moment hq hw).const_smul (2:ℝ)).sub
    (contDiff_one_iff_deriv.mp hP).2
  have ha : ∀ᶠ t : ℝ in 𝓝 0, |t| < q/4 :=
    (continuous_abs.tendsto (0:ℝ)).eventually_lt_const (by rw [abs_zero]; positivity)
  obtain ⟨D,hD,ho,h₀⟩ := mem_nhds_iff.mp (he.and ha)
  have h : F =ᵐ[(volume : Measure ℝ).restrict D] fun _ => 0 := by
    rw [Filter.EventuallyEq,ae_restrict_iff' ho.measurableSet]
    refine ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hc.continuousOn.locallyIntegrableOn ho.measurableSet) ?_
    intro f hf cf hs
    exact integrates hq hd hw hg hP hf cf fun t ht =>
      ⟨(hD (hs ht)).1,(hD (hs ht)).2.le⟩
  exact sub_eq_zero.mp
    (Measure.eqOn_open_of_ae_eq h ho hc.continuousOn continuousOn_const h₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Scale
end
