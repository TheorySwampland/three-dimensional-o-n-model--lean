module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Boundary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cluster.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Regular
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Cluster
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Reconstruction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization

/-! # The setting of an arbitrary nonzero magnetic limit

Along a subsequence the field in the box unit converges with all moments. The
limit there has every property used for thin readings, and the given limit is a
positive multiple of it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ

open Critical Critical.Interaction MeasureTheory NonGaussian Filter QFTInfra.Foundation
open Critical.Rotation (JointMirrors)
open QFTInfra.WightmanAxiom (JointDistribution)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}

private theorem side_open : IsOpen (side 1) := isOpen_lt continuous_const (continuous_apply _)

private theorem side_null : volume (frontier (side 1)) = 0 := by
  have hp := Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) 1 0
  rw [← volume_pi] at hp
  refine measure_mono_null (fun x hx => ?_) hp
  have hs : side 1 ⊆ {x : Point 2 | 0 ≤ x 1} := fun y hy => le_of_lt (show 0 < y 1 from hy)
  have h₁ : 0 ≤ x 1 := closure_minimal hs (isClosed_le continuous_const (continuous_apply _)) hx.1
  have h₂ : ¬ 0 < x 1 := fun h => hx.2 (side_open.interior_eq.symm ▸ h)
  exact le_antisymm (not_lt.mp h₂) h₁

theorem exists_setting (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) :
    ∃ (P : FieldLaw 2) (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)),
      Setting P M W ∧ IsPositiveMultiple μ P := by
  let hi := Mesh.input_of_free hν
  let w := varianceUnit ν hi.positive.twoPoint_nonneg
  have hF := Mesh.normalized_of_lattice (lattice_scaled hS w)
  obtain ⟨k, P, M, W, hk, _, hj, hr⟩ := hi.arbitrary_mesh hF a ha
  have hl : HasFieldLimit atTop (fun j => law ν S w ((a ∘ k) j)) P := hj.convergence
  have hv := ha.subseq hk
  have hP : P.toMeasure ≠ Measure.dirac (0 : Field 2) := by
    intro he
    have hpos := hj.nondegenerate.2 0 plateau plateau_ne_zero
    rw [he, integral_dirac] at hpos
    simp at hpos
  obtain ⟨m, η, hm, hη, -, hone⟩ := probe_extract hν hS plateau_ne_zero hv
  have hp := probe_pos hν hS plateau_ne_zero
  have h₁ := multiple_on_mesh hS hp (hv.subseq hm) (w := z)
    ((h.comp hk.tendsto_atTop).comp hm.tendsto_atTop) hμ hη.1 hone
  have h₂ := multiple_on_mesh hS hp (hv.subseq hm) (w := w)
    (hl.1.comp hm.tendsto_atTop) hP hη.1 hone
  refine ⟨P, M, W, ⟨?_, ?_, ?_, ?_, ?_⟩, h₁.trans h₂.symm⟩
  · exact FirstZero.RegularLaw.of_limit (fun j => FirstZero.law_regular hν hS w (a (k j))) hl
  · exact ⟨hr.moments, hr.os, hr.wick, hr.wightman, hr.centered⟩
  · exact JointMirrors.of_joint hj.joint hi.reflected hi.positive hi.pressure hj.vanishing
  · obtain ⟨C, hC, hc⟩ := Recovery.Smooth.Exterior.uniform hν Planar.Current.bounded_twist
    exact ⟨C, hC, (hc S hS w (a ∘ k) hv P hl.1).1⟩
  · exact fun X hX => Recovery.Block.Union.Boundary.cylinder hν hS hv hl.1 hP side_open
      side_null hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ
end
