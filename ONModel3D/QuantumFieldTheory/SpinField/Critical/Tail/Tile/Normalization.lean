module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Tile.Energy

/-! Both periodic samples have the same partition function. Their
joint normalizer is the square of this positive number, also equal
to the ordered layer integral with unperturbed vertical links. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Tile

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Layer
open scoped ENNReal Topology InnerProductSpace

variable {N : ℕ+}

variable {k d Q : ℕ}

def sampleLaw (N : ℕ+) (β : ℝ) (k : ℕ) : Measure (Copies N k) :=
  let μ := (torusLaw N β (dyadicProjection k)).toMeasure
  μ.prod μ

instance (N : ℕ+) (β : ℝ) (k : ℕ) : IsProbabilityMeasure (sampleLaw N β k) := by
  unfold sampleLaw
  infer_instance

theorem periodic_eq (N : ℕ+) (β : ℝ) (k : ℕ) :
    periodic N β k = (sampleLaw N β k).map extend := by
  have hm := (continuous_extendPeriod N (dyadicProjection k)).measurable
  exact Measure.map_prod_map _ _ hm hm

theorem sampleLaw_integral (β : ℝ) {F : Copies N k → ℝ} (hc : Continuous F) :
    (∫ p, F p ∂sampleLaw N β k) =
      (∫ p, F p * doubleWeight β p ∂doublePrior N k) /
        (torusPartition N β (dyadicProjection k))^2 := by
  let U := (torusLaw N β (dyadicProjection k)).toMeasure
  have hd : Continuous (fun p : Copies N k => F p * doubleWeight β p) :=
    hc.mul (continuous_doubleWeight N k β)
  change (∫ p, F p ∂U.prod U) = _
  rw [integral_prod F (hc.integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_prod _ (hd.integrable_of_hasCompactSupport (.of_compactSpace _))]
  unfold U
  rw [integral_torusLaw,sq,← div_div]
  congr 1
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with η
  rw [integral_torusLaw,div_mul_eq_mul_div,← integral_mul_const]
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  dsimp only [doubleWeight]
  ring

theorem periodic_integral (β : ℝ) (k : ℕ) {F : Pair N → ℝ} (hc : Continuous F) :
    (∫ p, F p ∂periodic N β k) =
      (∫ p, F (extend p) * doubleWeight β p ∂doublePrior N k) /
        (torusPartition N β (dyadicProjection k))^2 := by
  rw [periodic_eq,integral_map (continuous_extend N k).measurable.aemeasurable
    hc.aestronglyMeasurable]
  exact sampleLaw_integral β (hc.comp (continuous_extend N k))

theorem periodicIntegral_denominator (h : 2^(k+2) = d*Q) (N : ℕ+) (β : ℝ) :
    periodicIntegral (prior N k) (2^(k+2)) (layerWeight β) (blocks h) (Layer.cross β) =
      (torusPartition N β (dyadicProjection k))^2 := by
  rw [periodicIntegral,← (stack_preserving N k).integral_comp',sq]
  simp only [← doubleWeight_eq h]
  exact integral_prod_mul (torusWeight β (dyadicProjection k)) (torusWeight β (dyadicProjection k))

theorem denominator_pos (h : 2^(k+2) = d*Q) (N : ℕ+) (β : ℝ) :
    0 < periodicIntegral (prior N k) (2^(k+2)) (layerWeight β) (blocks h) (Layer.cross β) := by
  rw [periodicIntegral_denominator h]
  exact sq_pos_of_pos (torusPartition_pos _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Tile
end
