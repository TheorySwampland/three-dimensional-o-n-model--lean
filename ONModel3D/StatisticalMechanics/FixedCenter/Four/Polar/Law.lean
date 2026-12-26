module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar.Triangular
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal.Density
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Polar

/-! The law on time readings is the image of the independent
increment law. The inverse map gives the Gaussian factors in its Lebesgue
density without any additional Jacobian. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar

open Finset MeasureTheory PhaseDiagram
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {Δ : ℝ} {D : ℂ}

theorem continuous_prev {X : Type} [TopologicalSpace X] [One X] (j : Fin m) :
    Continuous (fun z : Fin m → X => prev z j) := by
  unfold prev
  split_ifs
  · exact continuous_const
  · exact continuous_apply _

theorem continuous_last {X : Type} [TopologicalSpace X] [One X] :
    Continuous (last (X := X) (m := m)) := by
  unfold last
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem continuous_increment : Continuous (increment (m := m)) :=
  continuous_pi fun i => (continuous_apply i).sub (continuous_prev i)

theorem continuous_accum : Continuous (accum (m := m)) :=
  continuous_pi fun _ => continuous_const.add (continuous_finsetSum _ fun j _ => continuous_apply j)

def equiv (m : ℕ) : (Fin m → ℂ) ≃ᵐ (Fin m → ℂ) where
  toFun := accum
  invFun := increment
  left_inv := increment_accum
  right_inv := accum_increment
  measurable_toFun := continuous_accum.measurable
  measurable_invFun := continuous_increment.measurable

instance steps_probability (m : ℕ) (Δ : ℝ) (D : ℂ) : IsProbabilityMeasure (steps m Δ D) := by
  unfold steps
  infer_instance

theorem steps_preserving (m : ℕ) (Δ : ℝ) (D : ℂ) :
    MeasurePreserving accum (steps m Δ D) (law m Δ D) :=
  ⟨continuous_accum.measurable, rfl⟩

instance probability (m : ℕ) (Δ : ℝ) (D : ℂ) : IsProbabilityMeasure (law m Δ D) :=
  (Measure.isProbabilityMeasure_map_iff continuous_accum.measurable.aemeasurable).mpr inferInstance

theorem increment_preserving (m : ℕ) (Δ : ℝ) (D : ℂ) :
    MeasurePreserving increment (law m Δ D) (steps m Δ D) :=
  MeasurePreserving.symm (equiv m) (steps_preserving m Δ D)

theorem continuous_density (Δ : ℝ) (D : ℂ) : Continuous (density (m := m) Δ D) :=
  continuous_finsetProd _ fun i _ => (Normal.continuous_pdf_right _ _).comp
    ((continuous_apply i).comp continuous_increment)

theorem density_pos (hΔ : 0 < Δ) (D : ℂ) (z : Fin m → ℂ) : 0 < density Δ D z :=
  prod_pos fun _ _ => Normal.pdf_pos hΔ _ _

theorem steps_eq (m : ℕ) (hΔ : 0 < Δ) (D : ℂ) :
    steps m Δ D = volume.withDensity
      (fun z => ∏ j, ENNReal.ofReal (Normal.pdf Δ ((Δ:ℂ) * D) (z j))) := by
  let g (z : ℂ) := ENNReal.ofReal (Normal.pdf Δ ((Δ:ℂ) * D) z)
  have hσ : SigmaFinite (volume.withDensity g) := by
    rw [show volume.withDensity g = _ from (Normal.gauss_eq hΔ ((Δ:ℂ) * D)).symm]
    infer_instance
  rw [steps, Normal.gauss_eq hΔ]
  exact Stiffness.Predict.pi_withDensity (X := fun _ : Fin m => ℂ)
    (μ := fun _ => volume) (f := fun _ => g) fun _ =>
      (Normal.continuous_pdf_right _ _).measurable.ennreal_ofReal

theorem law_eq (m : ℕ) (hΔ : 0 < Δ) (D : ℂ) :
    law m Δ D = volume.withDensity (fun z => ENNReal.ofReal (density Δ D z)) := by
  rw [law, steps_eq m hΔ]
  refine (Normal.preserving_density (accum_preserving m)
    (continuous_density Δ D).measurable.ennreal_ofReal (fun z => ?_)).map_eq
  rw [density, increment_accum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Normal.pdf_pos hΔ _ _).le)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_density (hΔ : 0 < Δ) (D : ℂ) (F : (Fin m → ℂ) → E) :
    (∫ z, F z ∂law m Δ D) = ∫ z, density Δ D z • F z := by
  rw [law_eq m hΔ, integral_withDensity_eq_integral_toReal_smul
    (continuous_density Δ D).measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_pos hΔ _ _).le]

theorem integrable_density (hΔ : 0 < Δ) (D : ℂ) (F : (Fin m → ℂ) → E) :
    Integrable F (law m Δ D) ↔ Integrable (fun z => density Δ D z • F z) := by
  rw [law_eq m hΔ, integrable_withDensity_iff_integrable_smul'
    (continuous_density Δ D).measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_pos hΔ _ _).le]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar
end
