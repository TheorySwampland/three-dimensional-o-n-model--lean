module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Fold.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Fold.Cauchy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Fold.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Fold.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Product

/-! The first family of six faces in a row. -/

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

theorem partialMean_le_initial (hν : Row β ν) (hf : Test n f) (k w : ℕ) :
    partialMean β ν k w f ≤ Family.mean β (initial k w) ν f := by
  have he (σ : SpinConfiguration 2) :
      Family.value β (initial k w) ν σ =
        ∏ p : Fin 3 × Bool, Door.factor β ν (face k w p.1 p.2) σ :=
    Fintype.prod_equiv label (fun t => Door.factor β ν ((initial k w).bonds t) σ)
      (fun p => Door.factor β ν (face k w p.1 p.2) σ) fun _ => rfl
  simp only [Family.mean, he]
  exact partialMean_le hν hf k w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Fold
end
