module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Slopes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Cost.Source

/-! The calibrated polar and arc estimates supply the
refinement on the source used for the endpoint prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Loop (Weight patch)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2} {η : ℝ × ℝ → ℝ}

theorem sourced (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Weight η) (hs : tsupport η ⊆ patch) (hn : 0 ≤ η)
    (hc : OnSource hν hS hp P (fun G ξ _ _ => Cap.Polar.Charges G ξ))
    (he : OnSource hν hS hp P (fun G ξ _ _ => Terminal.Target G ξ))
    (ha : OnSource hν hS hp P (fun G ξ _ _ => ∀ᶠ T in atTop, ∀ t, Fan.ArcPrice G (ξ T) t)) :
    Sourced hν hS hp P η := by
  obtain ⟨Y,hY,hslopes⟩ := slopes hν hS hp hw hs hc he ha
  have hd := Removal.decays (P := P) hν hS hp
  have hcaps := Cap.Polar.caps hν hS hp hd hc
  exact Rail.Cost.sourced hν hS hp hw hs hn fun hr =>
    Terminal.refined hν hS hp hw hs hr hd hcaps hY hslopes

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end
