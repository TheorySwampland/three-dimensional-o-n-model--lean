module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Generator
import Mathlib.Probability.Distributions.Gaussian.Real

/-! On a real line of tests a centered Gaussian moment generating
function is the exponential of the covariance form. The identity
principle extends this formula to every entire complex tilt. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical NonGaussian ProbabilityTheory MeasureTheory Filter
open scoped Topology

variable {μ : FieldLaw 2}

private theorem real_exponential (hm : RegularLaw μ) (hn : IsNondegenerate μ)
    (hg : ∀ u : SpinTest 2, IsGaussian (μ.toMeasure.map (fun ω => ω u))) (u : SpinTest 2) :
    (∫ ω, Real.exp (ω u) ∂μ.toMeasure) = Real.exp (hm.products.covariance u u / 2) := by
  have hx : AEMeasurable (fun ω : Field 2 => ω u) μ.toMeasure :=
    (continuous_eval_const u).aemeasurable
  have h := IsGaussian.eq_gaussianReal _ (hg u)
  rw [integral_map hx measurable_id.aestronglyMeasurable,
    variance_map measurable_id.aemeasurable hx, Function.id_comp, variance_eq_integral hx] at h
  simp only [id_eq, hn.1, sub_zero] at h
  have hp : 0 ≤ ∫ ω, (ω u)^2 ∂μ.toMeasure := integral_nonneg fun _ => sq_nonneg _
  have he := mgf_gaussianReal (HasLaw.mk hx h) 1
  rw [Real.coe_toNNReal _ hp] at he
  simp only [mgf, one_mul, mul_one, zero_add, sq] at he
  exact he

private theorem real_identity {F G : ℂ → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (h : ∀ s : ℝ, F s = G s) : F = G := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Complex.ofReal_ne_zero.mpr hx
  exact AnalyticOnNhd.eq_of_frequently_eq (fun z _ => hF.analyticAt z)
    (fun z _ => hG.analyticAt z) (ht.frequently (.of_forall h))

theorem gaussian_line_ne (hm : RegularLaw μ) (hn : IsNondegenerate μ)
    (hg : ∀ u : SpinTest 2, IsGaussian (μ.toMeasure.map (fun ω => ω u))) (x y : SpinTest 2)
    (he : Differentiable ℂ (fun s : ℂ =>
      ∫ ω, Complex.exp ((ω x : ℂ) + s * (ω y : ℂ)) ∂μ.toMeasure)) (s : ℂ) :
    (∫ ω, Complex.exp ((ω x : ℂ) + s * (ω y : ℂ)) ∂μ.toMeasure) ≠ 0 := by
  let B := hm.products.covariance
  let q (s : ℂ) := ((B x x : ℂ) + s * B y x + s * (B x y + s * B y y)) / 2
  have hq : Differentiable ℂ (fun s => Complex.exp (q s)) := by unfold q; fun_prop
  have eq := real_identity he hq (by
    intro t
    have h := congrArg Complex.ofReal (real_exponential hm hn hg (x + t • y))
    rw [← integral_complex_ofReal, Complex.ofReal_exp] at h
    change _ = Complex.exp ((B (x + t • y) (x + t • y) / 2 : ℝ) : ℂ) at h
    simpa only [q, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Complex.ofReal_exp, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat] using h)
  exact (congrFun eq s).trans_ne (Complex.exp_ne_zero _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
