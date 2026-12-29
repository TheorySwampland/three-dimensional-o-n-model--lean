module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Move.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Move.Pack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Move.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Moving and reflecting separated groups of deleted bonds in a row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Move

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Reverse
open Stress.Fixed.Construction.Reverse.Move
open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState shift translate)
open scoped Topology

variable {β : ℝ}

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open WallGate

variable {K : Type} {L J n m R : ℕ} {D : K → Finset LatticeBond} {A : K → Finset Site}
    {v : Site} {h : ℤ} {N : Normal} {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem word_move [Fintype K] (hν : Row β ν) (D : K → Finset LatticeBond)
    (v : Site) (σ : SpinConfiguration 2) :
    word β ν (moved D v) σ = shift v (word β ν D) σ := by
  change (∏ k, Door.factor β ν (moved D v k) σ) = ∏ k,
      Door.factor β ν (D k) (QFTInfra.LatticeMaximalCorrelation.translate v σ)
  exact Finset.prod_congr rfl fun k _ => (Door.factor_translate hν v (D k) σ).symm

theorem word_copy [Fintype K] (hν : Row β ν) (D : K → Finset LatticeBond)
    (hc : Cubic N) (h : ℤ) (σ : SpinConfiguration 2) :
    word β ν (copyBonds D hc h) σ = word β ν D σ * word β ν D (σ ∘ N.mirror h) := by
  unfold word
  rw [Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun k _ => ?_)
  exact (Door.factor_push (hc.maps h) (N.mirror_isometry h).injective
    (N.mirror_preserving hν.reflected h) (D k) σ).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Move
end
