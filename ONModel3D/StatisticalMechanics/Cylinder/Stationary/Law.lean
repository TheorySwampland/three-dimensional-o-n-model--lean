module

public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Wave

/-! The vacuum density gives a stationary layer probability invariant under rotations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary

open MeasureTheory
open scoped ENNReal ComplexConjugate

variable {N L : ℕ+} {β : ℝ} {m n : ℕ}

instance law_probability (N L : ℕ+) (β : ℝ) : IsProbabilityMeasure (law N L β) := by
  constructor
  have hi : Integrable (fun s => wave N L β s ^ 2) (Vacuum.law N L) :=
    FixedCenter.Large.Charge.integrable_of_continuous (Vacuum.law N L)
    ((wave N L β).continuous.pow 2)
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
    wave_mass, ENNReal.ofReal_one]

theorem integral_law (β : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Layer N L → E) :
    (∫ s, f s ∂law N L β) = ∫ s, (wave N L β s ^ 2 : ℝ) • f s ∂Vacuum.law N L := by
  have hw : Continuous (fun s => wave N L β s ^ 2) := (wave N L β).continuous.pow 2
  rw [law, integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)]

theorem integral_law_real (β : ℝ) (f : Layer N L → ℝ) :
    (∫ s, f s ∂law N L β) = ∫ s, wave N L β s ^ 2 * f s ∂Vacuum.law N L :=
  integral_law β f

theorem preserving (β : ℝ) (u : Layer N L ≃ₜ Layer N L)
    (hu : MeasurePreserving u (Vacuum.law N L) (Vacuum.law N L))
    (hk : ∀ s t, kernel β (u s) (u t) = kernel β s t) :
    MeasurePreserving u (law N L β) (law N L β) := by
  refine ⟨hu.measurable, ?_⟩
  classical
  ext A hA
  let w (s : Layer N L) := ENNReal.ofReal (wave N L β s ^ 2)
  rw [Measure.map_apply hu.measurable hA, law, withDensity_apply _ (hu.measurable hA),
    withDensity_apply _ hA, ← lintegral_indicator (hu.measurable hA), ← lintegral_indicator hA,
    ← hu.lintegral_comp_emb u.measurableEmbedding (A.indicator w)]
  refine lintegral_congr fun s => ?_
  simp [Set.indicator_apply, w, wave_fixed β u hu hk]

theorem turn_preserving (L : ℕ+) (β : ℝ) (g : GroupO N) :
    MeasurePreserving (Vacuum.turn L g) (law N L β) (law N L β) :=
  preserving β _ (Vacuum.turn_preserving L g) (Vacuum.kernel_turn β g)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary
end
