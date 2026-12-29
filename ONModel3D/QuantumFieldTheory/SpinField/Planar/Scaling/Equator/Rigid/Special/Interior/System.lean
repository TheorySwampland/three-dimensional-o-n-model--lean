module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity.Cluster

/-! # Radial data at one conformal cluster

The normalization is positive at this law. Its compact magnetic
moments and the radial geometry use the same normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Stress
open Selection.Letter.Packet.Field.Radial
open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}

theorem system (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hs : Scales Q Δ)
    (hc : Conformal (Magnetic.kernel Q) Δ) : System Q Δ := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hu := hg.unit hν hS hp hQ
  obtain ⟨_,hh⟩ := (Uniqueness.realizes_iff hν hS hp).mp hQ
  obtain ⟨h₁,h₂,h₃⟩ := Thermal.Dose.Sphere.Scale.critical hν hS hp hh hs hc
  have he : IsPositiveMultiple (normalizedLaw Q) Q := ⟨normalizer Q hu,rfl⟩
  obtain ⟨c,hc'⟩ := he.symm
  have h := (hg.allOrders hν hS hp hQ hc).1
  have hf : Stress.ConformalLaw Q Δ :=
    (congrArg (fun μ => Stress.ConformalLaw μ Δ) hc').mpr
      (Recovery.Layer.Match.Sphere.conformal_map h c.val)
  exact ⟨inv_pos.mpr (Real.sqrt_pos.mpr hu),hf,
    (normalized_regular hν hS hp hQ hu).1,
    hg.normalized_moments hν hS hp hQ hs,h₁,h₂,h₃⟩

theorem records (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) :
    OrthogonalLaw (normalizedLaw Q) ∧ ∃ M W, Reconstructs (normalizedLaw Q) M W := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hu := hg.unit hν hS hp hQ
  obtain ⟨M,W,hw,_⟩ := normalized_reconstruction hν hS hp hQ hu
  exact ⟨(normalized_regular hν hS hp hQ hu).2.1,M,W,hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
