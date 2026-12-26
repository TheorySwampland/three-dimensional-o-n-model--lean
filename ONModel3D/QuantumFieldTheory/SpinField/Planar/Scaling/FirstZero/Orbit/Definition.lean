module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return.Shift.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Mesh

/-! Samples in a single common two-point unit. Only the grid covariance
and its unit have full-mesh limits here. The magnetic words are read on
a specified tail of the dyadic meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Critical.Interaction Collision NonGaussian Filter QFTInfra.Foundation
open Return (Tail)
open Harmonic.Magnetic (mesh)
open QFTInfra.WightmanAxiom
open scoped Topology

abbrev lawAt (ν : State) (S : LatticeFamily) (z : UnitFn) (j : ℕ) := law ν S z (mesh j)

structure Sample (ν : State) (S : LatticeFamily) (z : UnitFn) (μ : FieldLaw 2)
    (Δ : ℝ) (U : Tail) : Prop extends Regular ν z Δ where
  raw : IsRawField S
  grid : GridLimit ν z (powerKernel Δ)
  limit : HasFieldLimit (U.val : Filter ℕ) (lawAt ν S z) μ
  reconstructs : ∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)), Reconstructs μ M W
  unit : UnitCovariance μ Δ
  regular : RegularLaw μ

theorem mesh_tendsto (U : Tail) : Tendsto mesh (U.val : Filter ℕ) atBot :=
  (Ratio.tendsto_atBot_of_vanishing (Harmonic.Magnetic.vanishing tendsto_id)).mono_left U.property

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {U : Tail}

theorem Sample.tendsto (h : Sample ν S z μ Δ U) (f g : List RealTest) :
    Tendsto (fun j => moment (lawAt ν S z j) f g) (U.val : Filter ℕ) (𝓝 (moment μ f g)) :=
  tendsto_moment h.limit f g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
end
