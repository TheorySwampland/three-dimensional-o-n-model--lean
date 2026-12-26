module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted.Integrability

/-! Equality of the complex and positive tilts on tests independent of
the frame given the full radial record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted

open Finset MeasureTheory PhaseDiagram Four.Stream
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ)

variable {F : Path N V E m → ℂ}

theorem inner_test (hΔ : 0 < Δ) {r : History N V E m} (hr : Supported r)
    (hf : ∀ θ, F (G.film r θ) = F (G.film r 1)) :
    (∫ θ, pull G Δ (fun z => G.boost t z * F z) (r,θ) ∂XY.product (Frame V E m)) =
      ∫ θ, pull G Δ (fun z => (G.ratio Δ t z : ℂ) * F z) (r,θ) ∂XY.product (Frame V E m) := by
  simp only [pull, Complex.real_smul, hf, ← mul_assoc]
  rw [integral_mul_const, integral_mul_const, Film.integral_ratio G hΔ hr t]
  simp only [Complex.ofReal_mul]

theorem path_integrable (hΔ : 0 < Δ) (hF : Measurable F)
    (hf : ∀ r, Supported r → ∀ θ, F (G.film r θ) = F (G.film r 1))
    (hB : Integrable (fun ω => G.boost t (G.path Δ ω) * F (G.path Δ ω)) (G.law m Δ))
    (hR : Integrable (fun ω => (G.ratio Δ t (G.path Δ ω) : ℂ) * F (G.path Δ ω))
      (G.law m Δ)) :
    (∫ ω, G.boost t (G.path Δ ω) * F (G.path Δ ω) ∂G.law m Δ) =
      ∫ ω, (G.ratio Δ t (G.path Δ ω) : ℂ) * F (G.path Δ ω) ∂G.law m Δ := by
  have hb : Measurable (fun z => G.boost t z * F z) := (Endpoint.continuous_boost G m t).measurable.mul hF
  have hr : Measurable (fun z => (G.ratio Δ t z : ℂ) * F z) := (Complex.continuous_ofReal.measurable.comp (measurable_ratio G t m Δ)).mul hF
  rw [integral_pull G hΔ hb.aestronglyMeasurable hB, integral_pull G hΔ hr.aestronglyMeasurable hR]
  exact integral_congr_ae ((Projection.ae_supported N V E m).mono fun r h =>
    inner_test G t hΔ h (hf r h))

theorem path (hΔ : 0 < Δ)
    (hi : Integrable (fun ω => G.boost t (G.path Δ ω)) (G.law m Δ))
    (hF : Measurable F) (hB : ∀ z, ‖F z‖ ≤ B)
    (hf : ∀ r, Supported r → ∀ θ, F (G.film r θ) = F (G.film r 1)) :
    (∫ ω, G.boost t (G.path Δ ω) * F (G.path Δ ω) ∂G.law m Δ) =
      ∫ ω, (G.ratio Δ t (G.path Δ ω) : ℂ) * F (G.path Δ ω) ∂G.law m Δ := by
  have hm := (hF.comp (Convert.continuous_path G m Δ).measurable).aestronglyMeasurable
    (μ := G.law m Δ)
  have he : ∀ᵐ ω ∂G.law m Δ, ‖F (G.path Δ ω)‖ ≤ B := ae_of_all _ fun _ => hB _
  exact path_integrable G t hΔ hF hf (hi.mul_bdd hm he)
    ((integrable_ratio G t hΔ hi).ofReal.mul_bdd hm he)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted
end
