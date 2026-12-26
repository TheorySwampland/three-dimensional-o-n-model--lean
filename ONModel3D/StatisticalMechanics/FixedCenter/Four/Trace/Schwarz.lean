module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace.Reflection

/-! An additive Cauchy inequality for the reflected integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace

open MeasureTheory PhaseDiagram LeeYang
open Large.Spectrum (Mirror)
open scoped ComplexConjugate

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T} (R : Mirror p 0)
  {F G H : (T → Spin N) → ℂ}

theorem form_sub_left (hF : Continuous F) (hG : Continuous G) (hH : Continuous H) :
    form R (fun σ => F σ - G σ) H = form R F H - form R G H := by
  simp only [form, sub_mul]
  exact integral_sub (integrable_form R hF hH) (integrable_form R hG hH)

theorem form_sub_right (hF : Continuous F) (hG : Continuous G) (hH : Continuous H) :
    form R H (fun σ => F σ - G σ) = form R H F - form R H G := by
  simp only [form, map_sub, mul_sub]
  exact integral_sub (integrable_form R hH hF) (integrable_form R hH hG)

theorem form_re_le (hF : Continuous F) (hG : Continuous G) (dF : DependsOn F R.half)
    (dG : DependsOn G R.half) :
    2 * (form R F G).re ≤ (form R F F).re + (form R G G).re := by
  have hd : DependsOn (fun σ => F σ - G σ) R.half :=
    fun _ _ h => congrArg₂ (· - ·) (dF h) (dG h)
  have hc : Continuous fun σ => F σ - G σ := hF.sub hG
  have h := form_nonneg R hc hd
  rw [form_sub_left R hF hG hc, form_sub_right R hF hG hF,
    form_sub_right R hF hG hG, Complex.sub_re, Complex.sub_re, Complex.sub_re,
    form_symm R hG hF] at h
  linarith only [h]

theorem align (w : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ (z * w).re = ‖w‖ := by
  by_cases hw : w = 0
  · exact ⟨1, norm_one, by simp [hw]⟩
  have hw' := norm_ne_zero_iff.mpr hw
  refine ⟨conj w / (‖w‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self hw']
  · rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hw'), Complex.ofReal_re]

theorem form_const_left (z : ℂ) (F G : (T → Spin N) → ℂ) :
    form R (fun σ => z * F σ) G = z * form R F G := by
  simp only [form, mul_assoc, integral_const_mul]

theorem form_const_both {z : ℂ} (hz : ‖z‖ = 1) (F : (T → Spin N) → ℂ) :
    form R (fun σ => z * F σ) (fun σ => z * F σ) = form R F F := by
  unfold form
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [map_mul, mul_mul_mul_comm, Complex.mul_conj', hz]
  simp

theorem form_le (hF : Continuous F) (hG : Continuous G) (dF : DependsOn F R.half)
    (dG : DependsOn G R.half) :
    2 * ‖form R F G‖ ≤ (form R F F).re + (form R G G).re := by
  obtain ⟨z, hz, hw⟩ := align (form R F G)
  have hd : DependsOn (fun σ => z * F σ) R.half :=
    fun _ _ h => congrArg (z * ·) (dF h)
  have h := form_re_le R (F := fun σ => z * F σ) (continuous_const.mul hF) hG hd dG
  rw [form_const_left, form_const_both R hz, hw] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace
end
