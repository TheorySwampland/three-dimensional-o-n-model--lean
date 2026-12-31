module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Physical.Planes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Estimate

/-! Both tilted planes act on the original source vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Critical Critical.Interaction MeasureTheory NonGaussian
open Selection.Speed (spacing)
open Loop.Time.Light.Plane (nested_le)

set_option maxHeartbeats 1200000 in
theorem transport {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P Transport := by
  intro hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY T hT
  have he : ∀ n, ((spacing ∘ t) n).val = (Real.exp (t n))⁻¹ := fun n => Real.exp_neg (t n)
  have hcy := Standard.disk hν hS hp hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY T
  have hf := (Rigid.Special.Interior.system hν hS hp hP hd hc).covariance
  obtain ⟨_,_,hm,-,-⟩ := Equator.Magnetic.reconstructs hν hS hp hP
  have hΔ := prepare_dimension hν hS hp hP hd
  have g := Sphere.calibrate hν hS hp hP hd
  exact Physical.planes r hν hS ha hl hn hu hW ht he hp hP hf K hm.1 g.2.1 hΔ g.2.2 T
    (zero_le_one.trans hT) g.1 hcy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
