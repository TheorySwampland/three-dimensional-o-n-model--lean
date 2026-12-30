module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Contraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Expansion.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.Color
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.Color

/-! Contraction with a traceless symmetric strain before taking a thermal limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Response.Root (contraction_affine raw weights)

variable {β : ℝ} {ν : Grid.Law} {k : ℕ} {ℓ M : ℝ} {A : Stress.Tensor}

theorem scalars_internalAverage (hν : Detect.Row β ν)
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (ℓ M K : ℝ) (c : Part) :
    let P := Grid.Net.plan W ν H k ℓ M
    internalAverage (P.scalars ν ℓ M K c) = P.scalars ν ℓ M K c := by
  let b : Length.Band := ⟨β,hν.band⟩
  rw [show ν = XY.freeState b from hν.state]
  funext σ
  let P := Grid.Net.plan W (XY.freeState b) H k ℓ M
  let X := P.scalars (XY.freeState b) ℓ M K c
  have hr (g : SpinGroup 2) : X (rotateConfig (spinAction g) σ) = X σ := by
    unfold X Grid.Plan.scalars Grid.raw
    refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun ω => ?_))
    exact congrArg (· - _) (Update.root_rotate b (Grid.Net.table_color W (XY.freeState b) H k ℓ M ω)
      M c (spinAction g) σ)
  change internalAverage X σ = X σ
  simp only [internalAverage,hr,integral_const,probReal_univ,one_smul]

theorem contraction_net (hν : Detect.Row β ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k : ℝ)) (hM : 1 ≤ M)
    (hA : A.IsSymm) (ht : A.trace = 0) (σ : SpinConfiguration 2) :
    let P := Grid.Net.plan W ν H k ℓ M
    Stress.Fixed.contraction A (Grid.Net.reading W ν H k ℓ M σ) =
      raw ν ℓ M ((k : ℝ)^3) P.law P.data (weights P A) σ := by
  obtain ⟨B,hB,hp⟩ := Gaussian.valid W ν H ℓ (by linarith only [hk] : 1 ≤ (k:ℝ)) hM
  exact contraction_affine hp one_pos hB hM
    (raw_affine_cubic hν W H k ℓ M)
    (scalars_internalAverage hν W H k ℓ M ((k : ℝ)^3)) hA ht σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work
end
