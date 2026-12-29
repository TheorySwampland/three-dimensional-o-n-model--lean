module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Assembly
import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved
import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit.Existence
import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Ward
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Existence
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Existence

/-! # A joint Euclidean scaling limit for the critical XY model

The bond current and one fixed finite-range tensor are inserted into the
same lattice words. Both can be replaced by magnetic pairs, which fixes
one mixed limit and transfers all laws of the two pure families to it. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open QFTInfra.Field.CorrelationFunction
open Critical Critical.Interaction NonGaussian Scaling MeasureTheory

/-- For a given normalized magnetic limit, the spin, the bond current
and a single local lattice tensor converge together. Each Ward identity
can be tested with insertions of the other conserved field. -/
theorem exists_joint_euclidean_limit
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ (Cj Ct : ℝ) (U : LocalTensor) (G : Mixed), IsJointLimit ν z K Δ Cj Ct U G := by
  obtain ⟨Cj, Bj, P, L, hJ, hB⟩ :=
    Current.Lattice.exists_lattice_current ν S hν hS z μ M W K Δ h
  obtain ⟨Bt, Q, T, D, u, hL, hu⟩ :=
    Stress.Fixed.Construction.exists_constant_normalization ν S hν hS z μ M W K Δ h
  obtain ⟨hU, hQl, _⟩ := localTensor_properties hν hS h hL hu
  obtain ⟨G, hs, hG⟩ := exists_split hν hS h hJ hB hL hu
  obtain ⟨hc, ht, hq⟩ := Conserved.conservation hs hJ.continuum.kernel hL.continuum.conformal
  exact ⟨Cj, _, _, G, jointLimit_of_parts hν hS h hJ.continuum.kernel hJ.separated hL.continuum
    hQl hU hs hG hc ht (conformal_ward hν hS h hL.continuum hs) hq⟩

/-- The same limit with a common space of OS and Wightman distributions. -/
theorem exists_joint_euclidean_limit_of_joint
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ)
    (h : Planar.Joint.Limit ν S z μ M W K Δ) :
    ∃ (Cj Ct : ℝ) (U : LocalTensor) (G : Mixed), IsJointLimit ν z K Δ Cj Ct U G :=
  exists_joint_euclidean_limit ν S hν hS z μ M W K Δ h.legacy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
