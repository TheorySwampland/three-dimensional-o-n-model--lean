module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Radial.Definition

/-! Integrability of a radial observable after angular averaging follows from that of the complex test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Radial

open Finset MeasureTheory PhaseDiagram Moderate LeeYang
open Four.Stream
open Large.Plane (localRatio)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

variable [Fintype V] [Fintype E] {G : Graph N V E} {t : E → ℝ}

open Lifted

variable (G t) {F : Stream.Path N V E m → ℝ}

theorem integrable_test (hΔ : 0 < Δ) (hF : Measurable F) (hp : ∀ z, 0 ≤ F z)
    (hf : ∀ r, Supported r → ∀ θ, F (G.film r θ) = F (G.film r 1))
    (hb : Integrable (fun ω => G.boost t (G.path Δ ω) * (F (G.path Δ ω) : ℂ)) (G.law m Δ)) :
    Integrable (fun ω => G.ratio Δ t (G.path Δ ω) * F (G.path Δ ω)) (G.law m Δ) := by
  have hC := Complex.continuous_ofReal.measurable.comp hF
  have hB := (integrable_pull G hΔ
    ((Endpoint.continuous_boost G m t).measurable.mul hC).aestronglyMeasurable).mp hb
  have hm : Measurable (fun z => G.ratio Δ t z * F z) := (measurable_ratio G t m Δ).mul hF
  rw [integrable_pull G hΔ hm.aestronglyMeasurable]
  have hR : Measurable (pull G Δ (fun z => G.ratio Δ t z * F z)) :=
    ((Convert.continuous_pathDensity G m Δ).measurable.smul hm).comp
      (Projection.film_preserving G m).measurable
  refine (integrable_prod_iff hR.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [(integrable_density G m hΔ).prod_right_ae, Projection.ae_supported N V E m]
      with r h hr
    simp only [pull, smul_eq_mul, Film.ratio_film G Δ hr,hf r hr]
    exact h.mul_const _
  · refine hB.integral_prod_left.re.congr ?_
    filter_upwards [Projection.ae_supported N V E m] with r hr
    have hx := inner_test G t (F := fun z => (F z : ℂ)) hΔ hr
      (fun θ => congrArg Complex.ofReal (hf r hr θ))
    change (∫ θ, pull G Δ (fun z => G.boost t z * (F z : ℂ)) (r,θ)
      ∂XY.product (Frame V E m)).re = _
    rw [hx]
    simp only [pull, Complex.real_smul, smul_eq_mul,← Complex.ofReal_mul,
      integral_complex_ofReal,Complex.ofReal_re]
    exact integral_congr_ae <| ae_of_all _ fun θ => (Real.norm_of_nonneg
      (mul_nonneg (Convert.pathDensity_pos G hΔ _).le
        (mul_nonneg (ratio_pos G t hΔ _).le (hp _)))).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Radial
end
