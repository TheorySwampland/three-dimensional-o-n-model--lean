module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Reconstruction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Deficit
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Result

/-! Transfer the existing non-Gaussian XY subsequence to the full probe
limit. The free state is fixed by the same free-box thermodynamic limit. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.WightmanAxiom
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {μ : FieldLaw 2}

/-- The original box unit includes the lattice volume. After identifying
the free laws the two samplings agree at every index of the known mesh. -/
theorem transfer (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hl : HasFieldLimit atBot (law ν S (probeUnit ν S p)) μ) (hn : IsNondegenerate μ)
    (hv : (∫ ω, (ω (componentTest 0 p)) ^ 2 ∂μ.toMeasure) = 1) :
    ∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)),
      HasNonGaussianMarginal μ ∧ FullDeficit ν S p μ ∧ Reconstructs μ M W ∧
      HasNonzeroTwoPoint (N := 2) W ∧ HasNonzeroTruncatedFourPoint W := by
  obtain ⟨ν', F, a, ρ, T, V, _, hν', hF, _, hf, hρ, _, h₂, h₄, hd⟩ :=
    exists_non_gaussian_xy_limit
  have he := StatisticalMechanics.free_unique hν' hν
  subst ν'
  let z := varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg
  have hbox := Mesh.normalized_of_lattice (lattice_scaled hS z)
  have hw : Tendsto (fun j => law ν S z (a j)) atTop (𝓝 ρ) := by
    refine hρ.convergence.1.congr fun j => ?_
    exact congrArg (fun G => ν.map G) (Mesh.normalized_eq hF hbox (hf j))
  have hne : ρ.toMeasure ≠ Measure.dirac (0 : Field 2) := by
    intro hz
    have h := hρ.nondegenerate.2 0 p hp
    rw [hz, integral_dirac] at h
    simp at h
  have hm := (multiple_on_mesh hS (probe_pos hν hS hp) hρ.mesh hw hne
    (hl.1.comp (Ratio.tendsto_atBot_of_vanishing hρ.mesh)) hv).symm
  obtain ⟨hdef, hng⟩ := fullDeficit_of_smul hl hd hm hn
  have hrec : Reconstructs ρ T V :=
    ⟨hρ.moments, hρ.os, hρ.wick, hρ.wightman, hρ.centered⟩
  obtain ⟨c, rfl⟩ := hm
  exact ⟨_, _, hng, hdef, reconstructs_smul hrec c, nonzero_smul h₂ h₄ c⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling
