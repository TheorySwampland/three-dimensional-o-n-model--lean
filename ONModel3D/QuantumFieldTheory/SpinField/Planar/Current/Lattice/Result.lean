module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Conclude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Nine
import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Base
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-!
# The XY angular current from the nearest-neighbor bond

The first theorem starts from a given conformal limit. The second starts
from the model alone, where the magnetic limit with its classification
is one hypothesis. The recovery of cubes and boxes and the approximation of
exponentials on sparse cubes are required at every such limit. The step for
nine rectangles gives both recoveries.
-/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice

open QFTInfra.Field.CorrelationFunction
open Critical Critical.Interaction NonGaussian Scaling MeasureTheory
open Stress.Fixed.Construction.Displacement (NineStep)
open Stress.Fixed.Construction.Displacement.Report (SingleBox)
open Stress.Shear.Net (Window.regular)
open Current.Lattice.Unique (Approximates)

/-- At every given normalized conformal limit, the bond and the
antisymmetric spin pair give one current with one two-point coefficient. -/
theorem exists_lattice_current_of
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hc : Recovery.CubeRecovery ν S z μ)
    (hb : SingleBox ν)
    (ha : Approximates (Window.regular hν hS h) h.reconstruction) :
    ∃ (C B : ℝ) (G : Mixed) (L : Insertion),
      IsLatticeCurrent ν S z μ K Δ C G L ∧ SpinPairMeasurement ν K Δ C B G :=
  Assembly.current_of_parts hν hS h bounded_twist hc
    (Assembly.currentKernel_of_split hν hS h bounded_twist hb
      (Identify.singleAgrees_of_approximates hν hS h bounded_twist hc ha))

/-- The same conclusion from the step for nine rectangles. -/
theorem exists_lattice_current_of_nine
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hs : NineStep hν)
    (ha : Approximates (Window.regular hν hS h) h.reconstruction) :
    ∃ (C B : ℝ) (G : Mixed) (L : Insertion),
      IsLatticeCurrent ν S z μ K Δ C G L ∧ SpinPairMeasurement ν K Δ C B G :=
  exists_lattice_current_of ν S hν hS z μ M W K Δ h
    (Recovery.of_nine hν hS h hs) (hs.singleBox hS h) ha

/-- Every free critical state has a conformal magnetic limit that
classifies all competing limits. -/
def HasMagneticLimit : Prop :=
  ∀ (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily),
    IsFreeBoundaryState betaChi ν → IsRawField S →
    ∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
      (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
      IsConformalScalingLimit ν S z μ M W K Δ ∧ ClassifiesScalingLimits ν S z μ W Δ

/-- One cube is recovered from magnetic records at every conformal limit. -/
def RecoversCube : Prop :=
  ∀ (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
    IsFreeBoundaryState betaChi ν → IsRawField S →
    IsConformalScalingLimit ν S z μ M W K Δ → Recovery.CubeRecovery ν S z μ

/-- Exponentials are approximated on sparse cubes at every conformal limit. -/
def HasApproximation : Prop :=
  ∀ (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ),
    Approximates (Window.regular hν hS h) h.reconstruction

/-- Starting from the model alone, the free state, the normalized
magnetic CFT, its classification of all competing limits and the current
arise together. No assumption on the stress tensor is made. -/
theorem exists_critical_xy_current_of (hm : HasMagneticLimit)
    (hq : RecoversCube) (hb : ∀ ν, IsFreeBoundaryState betaChi ν → SingleBox ν)
    (ha : HasApproximation) :
    0 < betaChi ∧
    ∃ (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily),
      IsFreeBoundaryState betaChi ν ∧ IsRawField S ∧
      ∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
        (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
        IsConformalScalingLimit ν S z μ M W K Δ ∧ ClassifiesScalingLimits ν S z μ W Δ ∧
        ∃ (C B : ℝ) (G : Mixed) (L : Insertion),
          IsLatticeCurrent ν S z μ K Δ C G L ∧ SpinPairMeasurement ν K Δ C B G := by
  obtain ⟨hβ, ν, S, hν, hS⟩ := ConformalFieldTheory.raw_input
  obtain ⟨z, μ, M, W, K, Δ, h, hc⟩ := hm ν S hν hS
  exact ⟨hβ, ν, S, hν, hS, z, μ, M, W, K, Δ, h, hc,
    exists_lattice_current_of ν S hν hS z μ M W K Δ h
      (hq ν S z μ M W K Δ hν hS h) (hb ν hν)
      (ha ν S z μ M W K Δ hν hS h)⟩

/-- The same conclusion from the step for nine rectangles in every free
critical state. -/
theorem exists_critical_xy_current_of_nine (hm : HasMagneticLimit)
    (hs : ∀ ν (hν : IsFreeBoundaryState betaChi ν), NineStep hν)
    (ha : HasApproximation) :
    0 < betaChi ∧
    ∃ (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily),
      IsFreeBoundaryState betaChi ν ∧ IsRawField S ∧
      ∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
        (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
        IsConformalScalingLimit ν S z μ M W K Δ ∧ ClassifiesScalingLimits ν S z μ W Δ ∧
        ∃ (C B : ℝ) (G : Mixed) (L : Insertion),
          IsLatticeCurrent ν S z μ K Δ C G L ∧ SpinPairMeasurement ν K Δ C B G := by
  obtain ⟨hβ, ν, S, hν, hS⟩ := ConformalFieldTheory.raw_input
  obtain ⟨z, μ, M, W, K, Δ, h, hc⟩ := hm ν S hν hS
  exact ⟨hβ, ν, S, hν, hS, z, μ, M, W, K, Δ, h, hc,
    exists_lattice_current_of_nine ν S hν hS z μ M W K Δ h (hs ν hν)
      (ha ν S z μ M W K Δ hν hS h)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice
end
