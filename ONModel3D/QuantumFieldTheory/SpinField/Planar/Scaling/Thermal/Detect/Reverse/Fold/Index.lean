module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Fold.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Fold.Family

/-! Splitting off the two faces normal to a given axis in a row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Fold

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Reverse
open Stress.Fixed.Construction.Reverse.Fold
open Critical Filter NonGaussian MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram WallGate Move
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {f : Observable}
  {K T : Type} {L J n m k d : ℕ} {i : Fin 3} {v : Site}

variable {P : Family (Panel K i.val)}

variable [Fintype K]

theorem value_split (P : Family (Panel K i.val)) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (σ : SpinConfiguration 2) :
    Family.value β P ν σ = Family.value β (faceEnd P true) ν σ * Family.value β (fixedGroup P) ν σ
        := by
  rw [← Family.value_sub P ν (divide i K) σ]
  unfold Family.value Move.word
  rw [Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) rfl ?_
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  rfl

theorem mean_eq_start (P : Family (Panel K i.val)) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (f : Observable) :
    Family.mean β P ν f = moment ν (Family.value β (faceEnd P true) ν) (f * Family.value β
        (fixedGroup P) ν) 0 := by
  rw [Family.mean, moment, QFTInfra.LatticeMaximalCorrelation.shift_zero]
  exact integral_congr_ae (.of_forall fun σ => by simp only [value_split P ν σ, Pi.mul_apply]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Fold
end
