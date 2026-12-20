module

public import ONModel3D.StatisticalMechanics.Prism.Sampling.Fourier
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Angular-frequency Fourier bounds in prism/sampling.md, lines 32–37
and 72–82. Absolute integrability of the first moment controls both the
derivative and the Lipschitz constant, even for measurable input data. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open MeasureTheory Filter
open scoped Topology

private theorem phase_norm (t y : ℝ) :
    ‖Complex.exp (-((t : ℂ) * Complex.I) * (y : ℂ))‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re]

theorem norm_fourier_le (φ : ℝ → ℂ) (t : ℝ) :
    ‖fourier φ t‖ ≤ ∫ y, ‖φ y‖ := by
  unfold fourier
  apply (norm_integral_le_integral_norm _).trans_eq
  simp only [norm_mul, phase_norm, one_mul]

variable {φ : ℝ → ℂ}

private theorem moment_norm (φ : ℝ → ℂ) (y : ℝ) :
    ‖-Complex.I * y * φ y‖ = |y| * ‖φ y‖ := by
  simp [Real.norm_eq_abs]

private theorem integrable_moment (hi : Integrable φ)
    (h₁ : Integrable (fun y => |y| * ‖φ y‖)) :
    Integrable (fun y : ℝ => -Complex.I * y * φ y) := by
  have hc : Continuous (fun y : ℝ => -Complex.I * y) := by fun_prop
  exact h₁.mono' (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (ae_of_all _ fun y => (moment_norm φ y).le)

theorem hasDerivAt_fourier (hi : Integrable φ)
    (h₁ : Integrable (fun y => |y| * ‖φ y‖)) (t : ℝ) :
    HasDerivAt (fourier φ) (fourier (fun y : ℝ => -Complex.I * y * φ y) t) t := by
  let K (s y : ℝ) := Complex.exp (-((s : ℂ) * Complex.I) * (y : ℂ))
  let ψ (y : ℝ) := -Complex.I * y * φ y
  have hc (s : ℝ) : Continuous (K s) := by unfold K; fun_prop
  have hi' : Integrable (fun y => K t y * φ y) := by
    refine hi.norm.mono' ((hc t).aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    simp only [K, norm_mul, phase_norm, one_mul, le_refl]
  have hm : Integrable ψ := integrable_moment hi h₁
  have hd (y s : ℝ) : HasDerivAt (fun z => K z y * φ y) (K s y * ψ y) s := by
    have h := ((((hasDerivAt_id' s).ofReal_comp.mul_const Complex.I).neg.mul_const (y : ℂ)).cexp)
    simpa only [K, ψ, Pi.neg_apply, Complex.ofReal_one, one_mul, mul_assoc] using h.mul_const (φ y)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => K s y * φ y) (F' := fun s y => K s y * ψ y)
    (x₀ := t) (s := Set.univ) univ_mem
    (Eventually.of_forall fun s => (hc s).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    hi' ((hc t).aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (ae_of_all _ fun y s _ => ?_) h₁ (ae_of_all _ fun y s _ => hd y s)).2
  rw [norm_mul, show ‖K s y‖ = 1 from phase_norm s y, one_mul]
  exact (moment_norm φ y).le

theorem contDiff_fourier (hi : Integrable φ)
    (h₁ : Integrable (fun y => |y| * ‖φ y‖)) : ContDiff ℝ 1 (fourier φ) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (hasDerivAt_fourier hi h₁ t).differentiableAt, ?_⟩
  rw [show deriv (fourier φ) = fourier (fun y : ℝ => -Complex.I * y * φ y) from
    funext fun t => (hasDerivAt_fourier hi h₁ t).deriv]
  exact continuous_fourier (integrable_moment hi h₁)

theorem norm_deriv_fourier_le (hi : Integrable φ)
    (h₁ : Integrable (fun y => |y| * ‖φ y‖)) (t : ℝ) :
    ‖deriv (fourier φ) t‖ ≤ ∫ y, |y| * ‖φ y‖ := by
  rw [(hasDerivAt_fourier hi h₁ t).deriv]
  exact (norm_fourier_le _ t).trans_eq (integral_congr_ae (ae_of_all _ (moment_norm φ)))

theorem norm_fourier_sub_le (hi : Integrable φ)
    (h₁ : Integrable (fun y => |y| * ‖φ y‖)) (s t : ℝ) :
    ‖fourier φ s - fourier φ t‖ ≤ (∫ y, |y| * ‖φ y‖) * |s-t| := by
  rw [← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hasDerivAt_fourier hi h₁ z).differentiableAt)
    (fun z _ => norm_deriv_fourier_le hi h₁ z) (Set.mem_univ t) (Set.mem_univ s)

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
