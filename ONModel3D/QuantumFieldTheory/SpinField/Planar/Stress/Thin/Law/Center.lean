module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Moment

/-! # Centering of the pin field in the strong-dual limit -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics
open scoped Topology

open OrderedPhase Laplace
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open scoped BoundedContinuousFunction ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s q : ℕ → ℕ}
    {μ : FieldLaw 1} {C : ℝ} {f : SpinTest 1}

private theorem center_at {t : ℕ} (hb : Bounds ν.toMeasure (H ν t) (Hπ ν t) C)
    (m : ℕ) (f : SpinTest 1) :
    (∫ ω, ω f ∂(law ν t m).toMeasure) = 0 := by
  rw [law, ProbabilityMeasure.toMeasure_map, integral_map (measurable_grid hb _).aemeasurable
    (continuous_eval_const f).aestronglyMeasurable]
  simp only [grid_apply, reading, Laplace.read]
  rw [integral_finsetSum _ (fun i _ => (((hb.bounded i).sub
    (Bounded.const 1)).const_mul _).integrable _)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, integral_sub ((hb.bounded i).integrable _) (integrable_const _), hb.mean]
  simp

theorem Row.center (r : Row ν s q μ C) (f : SpinTest 1) : (∫ ω, ω f ∂μ.toMeasure) = 0 := by
  have hseq (n : ℕ) :=
    And.intro (integrable_law_sq (r.control.bounds _ (r.width n)) (q n) f)
      (sq_scaled r.control (r.width n) (r.positive n) f)
  have hw := NonzeroQFT.integrable_sq_and_integral_le_of_tendsto r.converges
    (continuous_eval_const f) (fun n => (hseq n).1) (fun n => (hseq n).2)
  have ht := NonzeroQFT.tendsto_integral_of_sq_bounds r.converges (continuous_eval_const f) hw hseq
  exact tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds
    (Eventually.of_forall fun n => center_at (r.control.bounds _ (r.width n)) (q n) f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law
end
