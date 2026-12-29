module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Symmetry.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Surface

/-! Plane symmetries on the actual nested grid commute with physical time
translations and preserve every open local algebra. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le localNet)
open Recovery.Plane.Cone.Physical (translation translation_vacuum)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Geometry.Pulse (plane)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    {hν : IsFreeBoundaryState betaChi ν}
    {hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop} {ht : Tendsto t U atTop}

theorem grid_spatial_symmetry (g : Trace.Grid hν hW ht) (u : Motion (Hilbert hν (nested_le U hW) ht))
    (hu : u g.surface.vacuum = g.surface.vacuum)
    (hS : ∀ D, IsOpen D → conjugate u (localNet hν (nested_le U hW) ht D) =
      localNet hν (nested_le U hW) ht D)
    (hspace : ∀ y : ℂ, ∀ x, u ((translation hν hW ht).op (plane y) x) =
      (translation hν hW ht).op (plane y) (u x)) :
    (∀ p x, u ((translation hν hW ht).op p x) = (translation hν hW ht).op p (u x)) ∧
    ∀ O, IsOpen O → conjugate u (g.surface.net.alg O) = g.surface.net.alg O :=
  surface_spatial_symmetry g.speed g.generation.generated (translation_vacuum hν hW ht)
    g.cyclic g.covariant (spectrum hν hW ht) (fun _ hd => g.plane hd) hu hS hspace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null
end
