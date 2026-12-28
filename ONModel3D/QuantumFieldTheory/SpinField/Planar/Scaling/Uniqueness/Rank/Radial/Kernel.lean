module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Kernel.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Magnetic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Selection

/-! Fixed radial words test different magnetic Hilbert spaces through
their scalar pairings. The inverted word and the interior word are
separated for every cluster law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial

open Critical Thermal Stress Stress.Insertion.Radial
open NonGaussian (betaChi)
open Collision (State)
open scoped InnerProductSpace

variable {ν : State} {S : LatticeFamily} {p : RealTest}
    {Δ : ↥(clusterLaws ν S p) → ℝ} {σ : ↥(clusterLaws ν S p) → Crossing.Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))

include hν hS hp d

theorem scale_continuous (a : Word) : Continuous (fun x => a.scale (Δ x)) := by
  unfold Word.scale
  exact continuous_finsetProd _ fun i _ =>
    (Real.continuous_const_rpow (Geometry.radius_pos (a.nonzero i)).ne').comp
      ((dimension_continuous hν hS hp d).const_mul 2)

theorem pairing_continuous (a b : Word) :
    Continuous (fun x => pairing (magneticExtension (d x).K) (Δ x) a b) := by
  simp only [pairing, spin, magneticExtension_spin]
  exact ((scale_continuous hν hS hp d a).inv₀ fun x => (a.scale_pos (Δ x)).ne').mul
    (normalized_continuous hν hS hp d (Fin.append a.label b.label) (a.joint_distinct b))

theorem inner_vector_continuous (a b : Word) :
    Continuous (fun x => ⟪vector (magneticExtension (d x).K) (Δ x) a,
      vector (magneticExtension (d x).K) (Δ x) b⟫_ℝ) := by
  refine (pairing_continuous hν hS hp d a b).congr fun x => ?_
  obtain ⟨u,hu⟩ := (realizes_iff hν hS hp).mp x.property
  exact (inner_vector (Dose.Sphere.conformal (d x) hν hS hp hu) a b).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial
