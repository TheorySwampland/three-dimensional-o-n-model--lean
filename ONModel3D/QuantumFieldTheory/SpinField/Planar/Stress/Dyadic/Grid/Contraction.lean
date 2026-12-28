module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.CubeChain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Invariant

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Represent

/-! # Contraction of the actual net with an arbitrary symmetric traceless matrix -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open Mesh.Grid
open scoped ENNReal

variable {ν : Law} {k : ℕ} {ℓ M : ℝ} {A : Tensor}

theorem contraction_net (hν : IsFreeBoundaryState betaChi ν)
    (W : Window) (H : Marks) (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M)
    (hA : A.IsSymm) (ht : A.trace = 0) (σ : SpinConfiguration 2) :
    let P := Net.plan W ν H k ℓ M
    contraction A (Net.reading W ν H k ℓ M σ) =
      raw ν ℓ M ((k : ℝ)^3) P.law P.data (weights P A) σ :=
  contraction_affine (Net.valid_plan W H hν hk hℓ hM) (Signal.rate_pos _)
    ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)) hM
    (raw_affine_cubic hν W H k ℓ M)
    (Net.scalars_internalAverage hν W H k ℓ M ((k : ℝ)^3)) hA ht σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
