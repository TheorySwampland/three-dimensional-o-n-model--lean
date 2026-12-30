module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.System
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale.Critical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Conformal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The radial system at one primary cluster uses only the scaling and
conformal identities of that cluster. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Critical Critical.Interaction MeasureTheory NonGaussian
open Equator.Rigid (normalizedLaw normalizer Growth normalized_regular)
open Equator.Law (dimension)
open Selection.Letter.Packet.Field.Radial (System)
open Planar.Recovery.Layer.Match.Sphere (conformal_map)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2}

/-- The probe dimension gives the scaling exponent of a primary law. -/
theorem primary_dimension (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ primaryLaws ν S p) :
    Scales Q (dimension p Q) ∧ Conformal (Equator.Magnetic.kernel Q) (dimension p Q) := by
  obtain ⟨hq,Δ,hs,hc⟩ := hQ
  rw [Equator.Law.dimension_eq hν hS hp hq hs]
  exact ⟨hs,hc⟩

/-- Compact radial flow and a finite-dimensional low spectrum at the selected law. -/
theorem primary_system (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ primaryLaws ν S p) : System Q (dimension p Q) := by
  obtain ⟨hs,hc⟩ := primary_dimension hν hS hp hQ
  obtain ⟨u,h⟩ := (Uniqueness.realizes_iff hν hS hp).mp hQ.1
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hu := hg.unit hν hS hp hQ.1
  have he : IsPositiveMultiple (normalizedLaw Q) Q := ⟨normalizer Q hu,rfl⟩
  obtain ⟨c,he'⟩ := he.symm
  have hav := (hg.allOrders hν hS hp hQ.1 hc).1
  obtain ⟨h₁,h₂,h₃⟩ := Thermal.Dose.Sphere.Scale.critical hν hS hp h hs hc
  exact ⟨inv_pos.mpr (Real.sqrt_pos.mpr hu),
    (congrArg (fun μ => Stress.ConformalLaw μ (dimension p Q)) he').mpr (conformal_map hav c.val),
    (normalized_regular hν hS hp hQ.1 hu).1,hg.normalized_moments hν hS hp hQ.1 hs,h₁,h₂,h₃⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
