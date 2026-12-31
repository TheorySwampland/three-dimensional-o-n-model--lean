module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Signal.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Denominator.Linear
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Response.Limit
import Mathlib.Tactic

/-! Real coefficients of the stable approximants force the first
axial derivative to vanish. The mixed term from the transverse
insertion is imaginary and disappears on taking the real part. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Signal

open LeeYang MeasureTheory
open Response (Z avg curve)

variable {I : Type*} [Fintype I] {N : ℕ+} {a j k : Fin N} {H : (I → Spin N) → ℝ}

open Filter
open scoped Topology

theorem mean_axis (had : Admits a H) (d : I → ℝ) : mean H (projection d a) = 0 := by
  obtain ⟨hH,x,P,M,r,_,_,hr⟩ := had
  have he := Response.endpoint_zero hr hH (beam_none d a) (beam_none d a)
  have ht := (Complex.continuous_im.tendsto _).comp he.slope
  have hz : (avg H 0 (signal a (beam d a))).im = 0 := by
    refine tendsto_nhds_unique ht ?_
    simpa only [Function.comp_def, Complex.ofReal_im] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  have hv : signal a (beam d a) = fun σ => -Complex.I * (projection d a σ : ℂ) := by
    funext σ
    rw [signal_projection,phase,ite_eq_left rfl]
  rw [hv,Denominator.avg_smul,Denominator.avg_zero] at hz
  simpa using hz

theorem mean_bias (had : Admits a H) (x : I) : mean H (bias x a) = 0 := by
  classical
  have h := mean_axis had (Pi.single x 1)
  rwa [show projection (Pi.single x 1) a = bias x a from funext (projection_single x a)] at h

theorem axis_zero (had : Admits a H) (d : I → ℝ) :
    avg H 0 (signal a (beam d a)) = 0 := by
  have hv : signal a (beam d a) = fun σ => -Complex.I * (projection d a σ : ℂ) := by
    funext σ
    rw [signal_projection,phase,ite_eq_left rfl]
  rw [hv,Denominator.avg_smul,Denominator.avg_zero,mean_axis had,Complex.ofReal_zero,mul_zero]

private theorem avg_re {X : (I → Spin N) → ℂ} (hH : Continuous H) (hX : Continuous X) :
    (avg H 0 X).re = mean H (fun σ => (X σ).re) := by
  have hc : Continuous fun σ => X σ * (Real.exp (H σ) : ℂ) :=
    hX.mul (Complex.continuous_ofReal.comp hH.rexp)
  have he : (∫ σ, X σ * (Real.exp (H σ) : ℂ) ∂prior I N).re =
      ∫ σ, (X σ * (Real.exp (H σ) : ℂ)).re ∂prior I N :=
    (integral_re (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).symm
  simp only [avg,Response.Z_zero,Pi.zero_apply,add_zero,← Complex.ofReal_exp,mean]
  rw [div_eq_mul_inv,← Complex.ofReal_inv,Complex.re_mul_ofReal,he]
  simp only [Complex.re_mul_ofReal, div_eq_mul_inv]

theorem initial [DecidableEq I] (had : Admits a H) (haj : a ≠ j)
    (x : I) (s : ℝ) (d : I → ℝ) :
    (curve H 0 (signal a (Beam.site x a j s)) (signal a (beam d a))).re =
      mean H (fun σ => bias x a σ * projection d a σ) := by
  rw [curve,axis_zero had,mul_zero,zero_sub,Complex.neg_re,
    avg_re had.1 ((continuous_signal a (beam d a)).fun_mul (continuous_signal a _))]
  have he (σ : I → Spin N) : (signal a (beam d a) σ * signal a (Beam.site x a j s) σ).re =
      -(bias x a σ * projection d a σ) := by
    rw [signal_projection,phase,ite_eq_left rfl,Beam.signal_site x haj]
    simp [Complex.mul_re,Complex.mul_im,mul_comm]
  simp only [he,mean,neg_mul,integral_neg,neg_div,neg_neg]

theorem mean_terms (hH : Continuous H) (x : I) (a : Fin N) (d : I → ℝ) :
    mean H (fun σ => bias x a σ * projection d a σ) =
      ∑ i, d i * mean H (fun σ => bias x a σ * bias i a σ) := by
  have he (σ : I → Spin N) : bias x a σ * projection d a σ * Real.exp (H σ) =
      ∑ i, d i * (bias x a σ * bias i a σ * Real.exp (H σ)) := by
    rw [projection,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by unfold bias; ring
  simp only [mean,he]
  rw [integral_finsetSum]
  · simp only [integral_const_mul,Finset.sum_div,mul_div_assoc]
  intro i _
  exact ((((continuous_bias x a).fun_mul (continuous_bias i a)).fun_mul
    hH.rexp).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Signal
