module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Difference

/-! The continuum test generator is the negative divergence of the radial
current. Its centered lattice divergence gives a uniform second-order
approximation for every real word, including the reference pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate

open Critical NonGaussian MeasureTheory
open Speed (spacing)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (coord axisDerivative_coord)
open Observation.Lattice (value value_eq)

theorem generator_div (g : RealTest) :
    generator g = -∑ i : Fin 3, axisDerivative i (coord i g) := by
  ext x
  simp only [generator, sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.id_apply,
    sum_apply, ContinuousLinearMap.comp_apply, neg_apply, axisDerivative_coord, ite_true,
    add_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

def stencil (a : Spacing) (g : RealTest) : RealTest :=
  -∑ i : Fin 3, central a i (coord i g)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {n : ℕ}

def variationAt (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing)
    (l : Fin n → Fin 2) (f : Fin n → RealTest) : ℝ :=
  ∑ j, value ν a l (Function.update f j (stencil a (f j)))

theorem variation_error (l : Fin n → Fin 2) (f : Fin n → RealTest)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, (spacing t).val ≤ 1 →
      |variation (boxLaw hν S t) l f - variationAt ν (spacing t) l f| ≤ C * (spacing t).val ^ 2 := by
  choose B hB hb using fun (j : Fin n) (i : Fin 3) => central_error l f j hν i (coord i (f j))
  refine ⟨∑ j, ∑ i, B j i, Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun i _ => hB j i, fun t ht => ?_⟩
  simp only [variation, variationAt, ← value_eq _ _ hν hS, ← slot_apply _ _ _ hν,
    generator_div, stencil, map_neg, map_sum, neg_sub_neg, ← Finset.sum_sub_distrib,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => hb j i _ ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate
end
