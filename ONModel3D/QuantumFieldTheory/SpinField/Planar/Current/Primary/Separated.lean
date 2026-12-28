module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace.Result

/-!
# Lattice correlations of the splitting kernel

The kernel already has every property used in the replacement of bonds
by pairs. The words with one bond are the only remaining input for the
convergence of all mixed lattice correlations.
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
open Stress.Fixed.Construction.Displacement.Report (SingleBox)
open Lattice.Replace (SingleAgrees latticeCorrelations_of_single)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S₀ : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {C S : Type} [Fintype C] [Fintype S] [DecidableEq C] {n : ℕ}

theorem kernel_latticeCorrelations (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist)
    (hb : SingleBox ν) (hA : SingleAgrees ν z (kernel K Δ B)) :
    HasLatticeCorrelations ν (observable z) (kernel K Δ B) :=
  latticeCorrelations_of_single hν hS h ht hb hA
    (fun n l x hx => kernel_spin hν hS h ht B n l x hx) (kernel_uniform hν hS h ht B)
    (kernel_conformal hν hS h ht B)
    fun _ l x _ i => (kernel_multi K Δ B x).spin_linear l i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary
end
