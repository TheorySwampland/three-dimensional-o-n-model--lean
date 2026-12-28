module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Reweight.Event

/-! Integrate out the auxiliary marks under the chosen coupling. The
same conditional event probability is used on the full and cut graphs,
even for events that read bonds in the modified band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond

open MeasureTheory StatisticalMechanics PhaseDiagram
open scoped ENNReal

variable {A : Set Site} {E : Set Sample} {f : SpinConfiguration 2 → ℝ}

def chance (J : LatticeBond → ℝ) (E : Set Sample) (σ : SpinConfiguration 2) : ℝ :=
  (kernel J σ E).toReal

theorem chance_measurable (J : LatticeBond → ℝ) (he : MeasurableSet E) :
    Measurable (chance J E) :=
  ((kernel J).measurable_coe he).ennreal_toReal

theorem chance_nonneg (J : LatticeBond → ℝ) (E : Set Sample) (σ : SpinConfiguration 2) :
    0 ≤ chance J E σ := ENNReal.toReal_nonneg

theorem chance_le (J : LatticeBond → ℝ) (E : Set Sample) (σ : SpinConfiguration 2) :
    chance J E σ ≤ 1 := by
  unfold chance
  exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one

theorem Local.chance_depends (he : Local A E) (J : LatticeBond → ℝ) :
    DependsOn (chance J E) A :=
  fun _ _ h => congrArg ENNReal.toReal (he.depends J h)

theorem event_probability (J : LatticeBond → ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (he : MeasurableSet E) :
    (law J μ).toMeasure.real E = ∫ σ, chance J E σ ∂μ.toMeasure := by
  change (μ.toMeasure.bind (kernel J)).real E = _
  rw [measureReal_def, Measure.bind_apply he (kernel J).aemeasurable]
  exact (integral_toReal ((kernel J).measurable_coe he).aemeasurable
    (.of_forall fun _ => measure_lt_top _ _)).symm

theorem weighted_probability (J : LatticeBond → ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (he : MeasurableSet E) (hf : Measurable f) (hn : ∀ σ, 0 ≤ f σ) :
    ((law J μ).toMeasure.withDensity (fun ω => ENNReal.ofReal (f ω.1))).real E =
      ∫ σ, f σ * chance J E σ ∂μ.toMeasure := by
  have hw := Wall.kernel_weight measurable_fst (P := (law J μ).toMeasure)
    (μ := μ.toMeasure) rfl (keeps J) hf.ennreal_ofReal he
  change ((law J μ).toMeasure.withDensity ((fun σ => ENNReal.ofReal (f σ)) ∘ Prod.fst)).real E = _
  rw [measureReal_def, hw, integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun σ => mul_nonneg (hn σ) (chance_nonneg J E σ))
    (hf.mul (chance_measurable J he)).aestronglyMeasurable]
  refine congrArg ENNReal.toReal (lintegral_congr fun σ => ?_)
  rw [ENNReal.ofReal_mul (hn σ), chance, ENNReal.ofReal_toReal (measure_ne_top _ _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond
end
