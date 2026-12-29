module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Fold.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Move.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door.Flat

/-! The product and the mean of a family of flat deletion groups in a row. -/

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

namespace Family

variable {P : Family K} {Q : Family T}

variable [Fintype K]

def value (β : ℝ) (P : Family K) (ν : ProbabilityMeasure (SpinConfiguration 2)) : Observable :=
  Move.word β ν P.bonds

def mean (β : ℝ) (P : Family K) (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : Observable) :=
  ∫ σ, f σ * Family.value β P ν σ ∂ν.toMeasure

variable [Fintype T]

theorem value_sub (P : Family K) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (u : T ≃ K) (σ : SpinConfiguration 2) :
    Family.value β (P.sub u) ν σ = Family.value β P ν σ :=
  Fintype.prod_equiv u (fun t => Door.factor β ν (P.bonds (u t)) σ)
    (fun a => Door.factor β ν (P.bonds a) σ) fun _ => rfl

theorem value_join (P : Family K) (Q : Family T) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (σ : SpinConfiguration 2) :
    Family.value β (P.join Q) ν σ = Family.value β P ν σ * Family.value β Q ν σ := by
  rw [value, Move.word, Fintype.prod_sum_type]
  rfl

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Fold
end
