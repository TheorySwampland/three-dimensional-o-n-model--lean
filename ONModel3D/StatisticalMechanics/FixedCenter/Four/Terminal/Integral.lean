module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal.Ratio
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted.One

/-! The boosted arrow moment is a positive projection of the complex
window. Integrability follows from the same angular identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ) (i : Side E)

open Lifted (pull)

theorem project (hΔ : 0 < Δ) {r : History N V E m} (hr : Supported r) :
    (∫ θ, pull G Δ (Window.weight G t i.1 (scale i.2)) (r,θ) ∂XY.product (Frame V E m)) =
      (↑(∫ θ, pull G Δ (ratio G t i Δ) (r,θ) ∂XY.product (Frame V E m)) : ℂ) := by
  simp only [pull, Complex.real_smul, smul_eq_mul, ratio_film G t i Δ hr]
  rw [integral G t i hΔ hr, integral_mul_const, Film.integral_zero G hΔ hr, Complex.ofReal_inj]
  have hp := Film.total_pos G hΔ hr true 0
  field_simp

theorem inner_norm (hΔ : 0 < Δ) {r : History N V E m} (hr : Supported r) :
    (∫ θ, pull G Δ (Window.weight G t i.1 (scale i.2)) (r,θ) ∂XY.product (Frame V E m)).re =
      ∫ θ, ‖pull G Δ (ratio G t i Δ) (r,θ)‖ ∂XY.product (Frame V E m) := by
  rw [project G t i hΔ hr, Complex.ofReal_re]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  exact (Real.norm_of_nonneg (mul_nonneg (Convert.pathDensity_pos G hΔ (G.film r θ)).le
    (ratio_pos G t i hΔ _).le)).symm

theorem integrable_ratio (hΔ : 0 < Δ)
    (hi : Integrable (fun ω => Window.weight G t i.1 (scale i.2) (G.path Δ ω)) (G.law m Δ)) :
    Integrable (fun ω => ratio G t i Δ (G.path Δ ω)) (G.law m Δ) := by
  have hB := (Lifted.integrable_pull G hΔ
    (Window.continuous_weight G i.1 t (scale i.2) m).aestronglyMeasurable).mp hi
  have hm := measurable_ratio G t i m Δ
  rw [Lifted.integrable_pull G hΔ hm.aestronglyMeasurable]
  have hR : Measurable (pull G Δ (ratio (m := m) G t i Δ)) :=
    ((Convert.continuous_pathDensity G m Δ).measurable.smul hm).comp
      (Projection.film_preserving G m).measurable
  refine (integrable_prod_iff hR.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [(Lifted.integrable_density G m hΔ).prod_right_ae, Projection.ae_supported N V E m]
      with r h hr
    simp only [pull, smul_eq_mul, ratio_film G t i Δ hr]
    exact h.mul_const _
  · exact hB.integral_prod_left.re.congr
      ((Projection.ae_supported N V E m).mono fun _ hr => inner_norm G t i hΔ hr)

theorem expectation (hΔ : 0 < Δ)
    (hi : Integrable (fun ω => Window.weight G t i.1 (scale i.2) (G.path Δ ω)) (G.law m Δ)) :
    Integrable (moment G t i Δ) (G.law m Δ) ∧
    (↑(∫ ω, moment G t i Δ ω ∂G.law m Δ) : ℂ) =
      ∫ ω, Window.weight G t i.1 (scale i.2) (G.path Δ ω) ∂G.law m Δ := by
  have hm := integrable_ratio G t i hΔ hi
  rw [show moment (m := m) G t i Δ = fun ω => ratio G t i Δ (G.path Δ ω) from
    funext (moment_eq G t i hΔ)]
  refine ⟨hm, ?_⟩
  rw [Lifted.integral_pull G hΔ (measurable_ratio G t i m Δ).aestronglyMeasurable hm,
    Lifted.integral_pull G hΔ (Window.continuous_weight G i.1 t (scale i.2) m).aestronglyMeasurable hi,
    ← integral_complex_ofReal]
  exact integral_congr_ae ((Projection.ae_supported N V E m).mono fun _ hr =>
    (project G t i hΔ hr).symm)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal
end
