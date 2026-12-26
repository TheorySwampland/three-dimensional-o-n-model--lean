module

public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Composition

/-! The two-layer law has the same stationary marginal on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary

open MeasureTheory FixedCenter FixedCenter.Large
open scoped ENNReal ComplexConjugate

variable {N L : ℕ+} {β : ℝ} {m n : ℕ}

theorem map_fst (N L : ℕ+) (β : ℝ) (hm : 0 < m) :
    (pair N L β m).map Prod.fst = law N L β := by
  classical
  ext A hA
  have hp := (continuous_P N L β m).measurable.ennreal_ofReal
  rw [Measure.map_apply measurable_fst hA, pair, withDensity_apply _ (measurable_fst hA),
    ← lintegral_indicator (measurable_fst hA),
    lintegral_prod _ (hp.indicator (measurable_fst hA)).aemeasurable,
    ← lintegral_indicator_one hA]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ A <;> simp [hx, lintegral_P N L β hm]

theorem map_swap (N L : ℕ+) (β : ℝ) (m : ℕ) :
    (pair N L β m).map Prod.swap = pair N L β m := by
  classical
  ext A hA
  rw [Measure.map_apply measurable_swap hA, pair,
    withDensity_apply _ (measurable_swap hA), withDensity_apply _ hA,
    ← lintegral_indicator (measurable_swap hA), ← lintegral_indicator hA,
    ← lintegral_prod_swap (A.indicator (fun z => ENNReal.ofReal (P N L β m z.1 z.2)))]
  refine lintegral_congr fun z => ?_
  simp [Set.indicator_apply, P_symm β m z.1 z.2]

theorem map_snd (N L : ℕ+) (β : ℝ) (hm : 0 < m) :
    (pair N L β m).map Prod.snd = law N L β := by
  have h := map_fst N L β hm
  rw [← map_swap N L β m, Measure.map_map measurable_fst measurable_swap] at h
  exact h

theorem pair_probability (N L : ℕ+) (β : ℝ) (hm : 0 < m) :
    IsProbabilityMeasure (pair N L β m) := by
  apply (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
  rw [map_fst N L β hm]
  infer_instance

theorem integral_pair (β : ℝ) (m : ℕ) (f : Layer N L × Layer N L → ℝ) :
    (∫ z, f z ∂pair N L β m) =
      ∫ z, P N L β m z.1 z.2 * f z ∂(law N L β).prod (law N L β) := by
  rw [pair, integral_withDensity_eq_integral_toReal_smul
    (continuous_P N L β m).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (P_nonneg N L β m _ _), smul_eq_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary
end
