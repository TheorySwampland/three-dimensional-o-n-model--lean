module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Cluster
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gaussian
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Regular
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Rescale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Cluster
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Deficit
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Gaussian
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Reduction

/-! A positive first parameter rules out diagonal Wick factorization on
the box-normalized subsequence witnessing the given cluster law. The same
positive change of unit transports strict negativity for every quartet. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Critical.Interaction NonGaussian Filter MeasureTheory
open Collision (State)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}
  {d : Spacing} {A : Source}

theorem strict (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hm : μ ∈ cluster ν S p d) (ha : Valid A) (hz : 0 < first μ A) :
    ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
      fourthCumulant μ e f < 0 := by
  obtain ⟨η,hη,he⟩ := hm
  have hd : IsPositiveMultiple μ η := ⟨d,he.symm⟩
  have hv := (cluster_unit hν hS hp hη).2
  obtain ⟨a,hv',hl⟩ := hη
  let hi := Mesh.input_of_free hν
  let z := varianceUnit ν hi.positive.twoPoint_nonneg
  have hF := Mesh.normalized_of_lattice (lattice_scaled hS z)
  obtain ⟨k,ρ,M,W,hk,_,hj,hρ⟩ := hi.arbitrary_mesh hF a hv'
  have hw : HasFieldLimit atTop (fun j => law ν S z ((a ∘ k) j)) ρ := hρ.convergence
  have hn : ρ.toMeasure ≠ Measure.dirac (0 : Field 2) := by
    intro hzero
    have hx := hρ.nondegenerate.2 0 p hp
    rw [hzero, integral_dirac] at hx
    simp at hx
  have hu := multiple_on_mesh hS (probe_pos hν hS hp) (hv'.subseq hk) hw.1 hn
    (hl.comp hk.tendsto_atTop) hv
  obtain ⟨c,rfl⟩ := hd.trans hu.symm
  have hr := RegularLaw.of_limit (fun j => law_regular hν hS z ((a ∘ k) j)) hw
  rw [first_smul (continuous_generator hr ha).continuousAt c.property] at hz
  have hpos : 0 < first ρ A := pos_of_mul_pos_right hz (sq_nonneg _)
  have hng := marginal_of_first hr hρ.nondegenerate ha hpos
  have hnd : ¬ DiagonalWick ρ := fun hg =>
    (Pairing.diagonal_iff hν hF hρ).mp hg hng
  have hs := strict_of_not_diagonal hν hF hj hρ hnd
  intro e he f hf
  rw [fourthCumulant_map_smul]
  exact mul_neg_of_pos_of_neg (pow_pos c.property 4) (hs e he f hf).2.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
