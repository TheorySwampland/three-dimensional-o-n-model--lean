module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Permutation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Inversion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Uniform

/-!
# Primary correlations of the splitting kernel

Smoothness, symmetry, covariance and reflection positivity hold for
all currents and spins together. No statement about the lattice current
is used.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open Multiple
open Function Filter
open scoped Topology
open ScalarCurrentKernel (transform dimension)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S₀ : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {C S : Type} [Fintype C] [Fintype S] [DecidableEq C] {n : ℕ}

theorem kernel_primary (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ) :
    IsPrimaryCorrelation (kernel K Δ B) (dimension fun _ => Δ) transform where
  smooth n l := kernel_smooth hν hS h ht B n l
  permutation _ l _ hx π := kernel_permutation hν hS h ht B l hx π
  positive := kernel_positive hν hS h ht B
  primary :=
    { similarity := fun _ l _ hx _ u _ hQ hr => kernel_similar hν hS h ht B l hx hQ hr u
      inversion := fun _ l _ hx h₀ => kernel_inversion hν hS h ht B l hx h₀ }

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary
end
