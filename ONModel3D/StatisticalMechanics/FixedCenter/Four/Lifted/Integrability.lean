module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted.Pull
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint.Mark

/-! The conditional integral of the complex density is real and
nonnegative. Its integrability therefore controls the whole radial tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted

open Finset MeasureTheory PhaseDiagram Four.Stream
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ)

theorem inner_ratio (hΔ : 0 < Δ) {r : History N V E m} (hr : Supported r) :
    (∫ θ, pull G Δ (G.boost t) (r,θ) ∂XY.product (Frame V E m)).re =
      ∫ θ, ‖pull G Δ (G.ratio Δ t) (r,θ)‖ ∂XY.product (Frame V E m) := by
  have hn (θ : Frame V E m → Circle) :
      ‖pull G Δ (G.ratio Δ t) (r,θ)‖ =
        G.pathDensity Δ (G.film r θ) * G.ratio Δ t (G.film r θ) := by
    rw [pull, smul_eq_mul, Real.norm_of_nonneg]
    exact mul_nonneg (Convert.pathDensity_pos G hΔ _).le (ratio_pos G t hΔ _).le
  simp_rw [hn]
  have h := Film.integral_ratio G hΔ hr t
  rw [integral_complex_ofReal] at h
  simp only [pull, Complex.real_smul, h, Complex.ofReal_re]

theorem integrable_ratio (hΔ : 0 < Δ)
    (hi : Integrable (fun ω => G.boost t (G.path Δ ω)) (G.law m Δ)) :
    Integrable (fun ω => G.ratio Δ t (G.path Δ ω)) (G.law m Δ) := by
  have hB := (integrable_pull G hΔ (Endpoint.continuous_boost G m t).aestronglyMeasurable).mp hi
  have hm := measurable_ratio G t m Δ
  rw [integrable_pull G hΔ hm.aestronglyMeasurable]
  have hR : Measurable (pull G Δ (G.ratio (m := m) Δ t)) :=
    ((Convert.continuous_pathDensity G m Δ).measurable.smul hm).comp
      (Projection.film_preserving G m).measurable
  refine (integrable_prod_iff hR.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [(integrable_density G m hΔ).prod_right_ae, Projection.ae_supported N V E m]
      with r h hr
    simp only [pull, smul_eq_mul, Film.ratio_film G Δ hr]
    exact h.mul_const _
  · exact hB.integral_prod_left.re.congr
      ((Projection.ae_supported N V E m).mono fun _ hr => inner_ratio G t hΔ hr)

theorem integrable_ratio_sq (hΔ : 0 < Δ)
    (hi : Integrable (fun ω => G.boost (fun e => 2*t e) (G.path Δ ω)) (G.law m Δ)) :
    Integrable (fun ω => G.ratio Δ t (G.path Δ ω) ^ 2) (G.law m Δ) := by
  refine (integrable_ratio G _ hΔ hi).mono'
    (((measurable_ratio G t m Δ).comp (Convert.continuous_path G m Δ).measurable).pow_const
      (2 : ℕ)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact ratio_sq G t hΔ _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted
end
