module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Polar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Prepared
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm

/-! The first variation on actual source grids. The input is spherical
rotation covariance and the rate of preparation in the complement of
each fixed disk. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner

open Critical Critical.Interaction MeasureTheory NonGaussian
open Rigid.Special.Axis

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2}

theorem polar_source (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hR : OnSource hν hS hp P (fun G ξ _ _ => Rotations G ξ))
    (hY : OnSource hν hS hp P Prepared) :
    OnSource hν hS hp P (fun G ξ _ _ => ∀ T : ℝ, 1 ≤ T → Polar G (ξ T)) := by
  intro hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hZ T hT
  have hd := hR hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hZ
  have hy := hY hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hZ
  have h₀ : Chart.Circular G := fun {_ _ _ _ _ _} =>
    Chart.physical hν hS hp hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hZ
  let q := MagneticNet.Disk.source hν hS ha hl hn hu hW ht (fun n => Real.exp_neg (t n)) K
  exact polar q (Sphere.vector_norm ..) hd h₀ (hy T hT)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner
