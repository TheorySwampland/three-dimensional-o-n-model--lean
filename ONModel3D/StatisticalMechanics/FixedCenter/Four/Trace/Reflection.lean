module

public import ONModel3D.StatisticalMechanics.Susceptibility.Turn.Mirror
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Local

/-! The complex reflection form of the unweighted spin product. Its real
diagonal is the sum of the two ordinary real reflection forms, which are
nonnegative even when the mirror fixes sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace

open MeasureTheory PhaseDiagram LeeYang
open Large.Spectrum (Mirror mirror_nonneg)
open scoped ComplexConjugate

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T} (R : Mirror p 0)
  {F G : (T → Spin N) → ℂ}

def form (F G : (T → Spin N) → ℂ) : ℂ :=
  ∫ σ, F σ * conj (G (σ ∘ R.map)) ∂prior T N

omit [Fintype T] in
theorem continuous_reflect : Continuous fun σ : T → Spin N => σ ∘ R.map :=
  continuous_pi fun _ => continuous_apply _

theorem integrable_form (hF : Continuous F) (hG : Continuous G) :
    Integrable (fun σ => F σ * conj (G (σ ∘ R.map))) (prior T N) :=
  (hF.mul (Complex.continuous_conj.comp (hG.comp (continuous_reflect R)))).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem form_re (hF : Continuous F) (hG : Continuous G) :
    (form R F G).re = ∫ σ, (F σ * conj (G (σ ∘ R.map))).re ∂prior T N :=
  (integral_re (integrable_form R hF hG)).symm

theorem form_symm (hF : Continuous F) (hG : Continuous G) :
    (form R F G).re = (form R G F).re := by
  rw [form_re R hF hG, form_re R hG hF]
  refine Eq.trans (integral_spinProduct_reindex R.equiv _).symm ?_
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have hm : (σ ∘ R.map) ∘ R.map = σ := funext fun x => congrArg σ (R.involutive x)
  change (F (σ ∘ R.map) * conj (G ((σ ∘ R.map) ∘ R.map))).re = _
  rw [hm]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem real_nonneg {H : (T → Spin N) → ℝ} (hc : Continuous H) (hd : DependsOn H R.half) :
    0 ≤ ∫ σ, H σ * H (σ ∘ R.map) ∂prior T N := by
  have h := mirror_nonneg (β := 0) le_rfl R.involutive R.cover R.fixed
    (a := fun (_ : Unit) (_ : T → Spin N) => (0 : ℝ)) (fun _ => continuous_const)
    (fun _ _ _ _ => rfl) hc hd
  simpa only [zero_mul, Real.exp_zero, mul_one] using h

theorem form_nonneg (hc : Continuous F) (hd : DependsOn F R.half) :
    0 ≤ (form R F F).re := by
  have hr : Continuous fun σ => (F σ).re := Complex.continuous_re.comp hc
  have hi : Continuous fun σ => (F σ).im := Complex.continuous_im.comp hc
  have ha := real_nonneg R hr (fun _ _ h => congrArg Complex.re (hd h))
  have hb := real_nonneg R hi (fun _ _ h => congrArg Complex.im (hd h))
  have h1 : Integrable (fun σ => (F σ).re * (F (σ ∘ R.map)).re) (prior T N) :=
    (hr.mul (hr.comp (continuous_reflect R))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2 : Integrable (fun σ => (F σ).im * (F (σ ∘ R.map)).im) (prior T N) :=
    (hi.mul (hi.comp (continuous_reflect R))).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [form_re R hc hc]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
  rw [integral_add h1 h2]
  exact add_nonneg ha hb

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace
end
