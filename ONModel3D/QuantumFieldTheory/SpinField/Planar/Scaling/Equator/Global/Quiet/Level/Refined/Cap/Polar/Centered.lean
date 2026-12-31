module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Polar.Entropy

/-! Apply the polar entropy identity at the actual unit sources. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Polar

open Critical Critical.Interaction Filter MeasureTheory NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2}

theorem centered (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hl : OnSource hν hS hp P Law) : OnSource hν hS hp P Entropy := by
  intro hP Δ hΔ hc τ ht hf hn U hu W hW ρ hρ x X r ha G K hD hY
  exact (hl hP Δ hΔ hc τ ht hf hn U hu W hW ρ hρ x X r K hD hY).entropy
    (fun _ => Sphere.vector_norm ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Polar
