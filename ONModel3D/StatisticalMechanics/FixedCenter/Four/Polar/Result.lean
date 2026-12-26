module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar.Integral
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar.Marginal

/-! Marginal and polar integral formulas of a finite Gaussian
branch, response/trace.md (3)–(5) and centerstep/stream.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar

open Finset MeasureTheory PhaseDiagram
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {Δ : ℝ} {D : ℂ}

theorem measurable_law (m : ℕ) (hΔ : 0 < Δ) : Measurable (law m Δ) := by
  rw [show law m Δ = _ from funext (law_drift m hΔ)]
  apply measurable_withDensity
  exact (((continuous_tilt _).comp (continuous_fst.prodMk
    (continuous_last.comp continuous_snd))).measurable).ennreal_ofReal

theorem measurable_joint (m : ℕ) (hΔ : 0 < Δ) : Measurable (joint m Δ) :=
  (Measure.measurable_map _ measurable_parts).comp (measurable_law m hΔ)

theorem integral_drift (hΔ : 0 < Δ) (A C : ℂ) (F : (Fin m → ℂ) → ℂ) :
    (∫ z, F z ∂law m Δ (A * conj C)) =
      ∫ z, Normal.branch (m * Δ) 0 A C (last z) * F z ∂law m Δ 0 := by
  have ht : Continuous (fun z : Fin m → ℂ => tilt (m * Δ) (A * conj C) (last z)) :=
    (continuous_tilt _).comp (continuous_const.prodMk continuous_last)
  rw [law_drift m hΔ, integral_withDensity_eq_integral_toReal_smul ht.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (tilt_pos _ _ _).le, Complex.real_smul, tilt_branch]

theorem integral_branch (m : ℕ) (hΔ : 0 < Δ) (a : ℝ) (A C : ℂ) :
    (∫ z, Normal.branch (m * Δ) a A C (last z) ∂law m Δ 0) = 1 := by
  have h := last_centered m hΔ
  rw [← Normal.integral_branch (by positivity : 0 ≤ (m:ℝ)*Δ) a A C, ← h.map_eq,
    integral_map h.measurable.aemeasurable]
  rw [h.map_eq]
  exact (Normal.integrable_branch _ _ _ _).aestronglyMeasurable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_mesh {F : (Fin m → ℂ) → E} (hF : Integrable F (law m Δ D)) :
    (∫ z, F z ∂law m Δ D) = ∫ W, F (position Δ D W) ∂Mesh.law m (Fin 2) Δ := by
  have h := position_preserving m Δ D
  rw [← h.map_eq, integral_map h.measurable.aemeasurable
    (by rw [h.map_eq]; exact hF.aestronglyMeasurable)]

theorem integral_eval (hΔ : 0 < Δ) (D : ℂ) (j : Fin m) {F : ℂ → E}
    (hF : Integrable F (Normal.gauss (time Δ j) (1 + (time Δ j : ℂ) * D))) :
    (∫ z, F (z j) ∂law m Δ D) = ∫ u, F u ∂Normal.gauss (time Δ j) (1 + (time Δ j : ℂ) * D) := by
  have h := evaluate hΔ D j
  rw [← h.map_eq, integral_map h.measurable.aemeasurable
    (by rw [h.map_eq]; exact hF.aestronglyMeasurable)]

theorem integral_last (hΔ : 0 < Δ) (D : ℂ) {F : ℂ → E}
    (hF : Integrable F (Normal.gauss (m*Δ) (1 + ((m*Δ:ℝ):ℂ) * D))) :
    (∫ z, F (last z) ∂law m Δ D) = ∫ u, F u ∂Normal.gauss (m*Δ) (1 + ((m*Δ:ℝ):ℂ) * D) := by
  have h := last_preserving m hΔ D
  rw [← h.map_eq, integral_map h.measurable.aemeasurable
    (by rw [h.map_eq]; exact hF.aestronglyMeasurable)]

theorem integral_zero (hΔ : 0 < Δ) {F : (Fin m → ℂ) → E} (hF : Integrable F (law m Δ 0)) :
    (∫ z, F z ∂law m Δ 0) =
      ∫ T, ∫ ω, (base Δ T * weight Δ T ω) • F (points T ω) ∂XY.product (Fin m) ∂radii m := by
  rw [integral_law hΔ hF]
  simp only [tilt_zero, mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar
end
