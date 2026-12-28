module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Strong.Main
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Quadratic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Nine
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-!
# Independent lattice point splittings of the current

The mixed limits and the local strong limits hold for the bond, for a
moving lattice pair and for a continuum pair. The recovery in one
box and the transfer of quadratic predictions between two radii are
hypotheses. They follow from the step for nine rectangles and the detection
of odd windows.
-/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open QFTInfra.Field.CorrelationFunction
open Critical Critical.Interaction NonGaussian Scaling MeasureTheory Filter
open Stress.Fixed.Construction.Displacement (NineStep)
open Stress.Fixed.Construction.Displacement.Report (SingleBox)

/-- In the unit of the measured current, moving spin pairs at all
intermediate lengths give the same mixed limits. For a single insertion
one has local L^(12/11) convergence through magnetic coincidences. -/
theorem current_point_splitting_of
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (C B : ℝ) (G : Mixed) (L : Insertion)
    (hJ : IsLatticeCurrent ν S z μ K Δ C G L) (hB : SpinPairMeasurement ν K Δ C B G)
    (hs : SingleBox ν) (hq : QuadraticTransfer) :
    (∀ ξ : Site, ξ ≠ 0 → 0 < twoPoint ν ξ) ∧
    (∀ᶠ n in atTop, 0 < axialCoefficient ν 0 n) ∧
    HasMixedLimit ν z G ∧ HasStrongLimit ν z K Δ B G := by
  have ht := bounded_twist
  have hc := hJ.continuum.kernel.conformal
  have hr := replaces_of_current hν hS h ht hs hq hJ hB
  obtain ⟨h₁, h₂, h₃⟩ := separated_of_transfer hν hS h ht hs hq hJ hB
  refine ⟨h₁, h₂, h₃, ?_, ?_⟩
  · intro a ha c hf m l
    cases c with
    | bond i =>
      exact Contact.bond_strongLimit_of_twist hν hS h ht hJ.separated
        (fun n l => (hc.correlations.smooth n l).continuousOn) ha i l
    | pair ξ => exact Strong.pair_strongLimit hν hS h ht hB hJ.separated hc hr ha hf l
  · intro m l v hv k hk
    exact Current.Insertion.continuum_strongLimit hν hS h
      (Current.Insertion.pairLimit_of_multiple hB.splitting) hc.correlations.smooth l hv hk

/-- The same limits from the step for nine rectangles and the detection of
odd windows. -/
theorem current_point_splitting_of_nine
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (C B : ℝ) (G : Mixed) (L : Insertion)
    (hJ : IsLatticeCurrent ν S z μ K Δ C G L) (hB : SpinPairMeasurement ν K Δ C B G)
    (hs : NineStep hν) (hd : Sector.OddDetection ν) :
    (∀ ξ : Site, ξ ≠ 0 → 0 < twoPoint ν ξ) ∧
    (∀ᶠ n in atTop, 0 < axialCoefficient ν 0 n) ∧
    HasMixedLimit ν z G ∧ HasStrongLimit ν z K Δ B G :=
  current_point_splitting_of ν S hν hS z μ M W K Δ h C B G L hJ hB (hs.singleBox hS h)
    (Sector.quadraticTransfer hν bounded_twist (hs.singleBox hS h) hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
