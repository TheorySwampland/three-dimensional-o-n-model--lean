module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Cluster
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Reconstruction
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! On a witnessing mesh the probe law has a subsequence converging in
all mixed moments. The box normalization gives a reconstruction there,
which transfers to the probe law by one positive change of unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.WightmanAxiom
open Collision (State)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}

theorem cluster_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hm : μ ∈ clusterLaws ν S p) :
    ∃ a : ℕ → Spacing, Vanishing a ∧
      HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (a j)) μ := by
  have := OrderedPhase.fieldLaw_t2Space 2
  obtain ⟨a,ha,hl⟩ := hm
  obtain ⟨k,ρ,hk,ht,_⟩ := probe_extract hν hS hp ha
  have he : ρ = μ := tendsto_nhds_unique ht.1 (hl.comp hk.tendsto_atTop)
  exact ⟨a ∘ k,ha.subseq hk,he ▸ ht⟩

theorem cluster_reconstructs (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hm : μ ∈ clusterLaws ν S p) :
    ∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)), Reconstructs μ M W := by
  have hv := (cluster_unit hν hS hp hm).2
  obtain ⟨a,ha,hl⟩ := hm
  let hi := Mesh.input_of_free hν
  let z := varianceUnit ν hi.positive.twoPoint_nonneg
  have hF := Mesh.normalized_of_lattice (lattice_scaled hS z)
  obtain ⟨k,ρ,M,W,hk,_,_,hρ⟩ := hi.arbitrary_mesh hF a ha
  have hw : HasFieldLimit atTop (fun j => law ν S z ((a ∘ k) j)) ρ := hρ.convergence
  have hn : ρ.toMeasure ≠ Measure.dirac (0 : Field 2) := by
    intro hz
    have hx := hρ.nondegenerate.2 0 p hp
    rw [hz, integral_dirac] at hx
    simp at hx
  have hu := (multiple_on_mesh hS (probe_pos hν hS hp) (ha.subseq hk) hw.1 hn
    (hl.comp hk.tendsto_atTop) hv).symm
  have hr : Reconstructs ρ M W := ⟨hρ.moments,hρ.os,hρ.wick,hρ.wightman,hρ.centered⟩
  obtain ⟨c,rfl⟩ := hu
  exact ⟨_,_,reconstructs_smul hr c⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat
