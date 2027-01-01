module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Network
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slope.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Polar.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Polar.Centered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slice.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Removal.Result

/-! Apply the schedule and the arc estimates on one common
auxiliary table. The table is selected after the countable tests
for both the arc means and all the binary subdivisions are fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Loop (Weight patch)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2} {η : ℝ × ℝ → ℝ}

theorem slopes (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Weight η) (hs : tsupport η ⊆ patch)
    (hc : OnSource hν hS hp P (fun G ξ _ _ => Cap.Polar.Charges G ξ))
    (he : OnSource hν hS hp P (fun G ξ _ _ => Terminal.Target G ξ))
    (ha : OnSource hν hS hp P (fun G ξ _ _ => ∀ᶠ T in atTop, ∀ t, Fan.ArcPrice G (ξ T) t)) :
    ∃ Y, Terminal.Test Y ∧ OnSource hν hS hp P (Terminal.Slopes η Y) := by
  obtain ⟨Y,hY,htest⟩ := (schedule.and Slope.requires_arc).adapted
  refine ⟨Y,hY,Slope.physical hν hS hp hw hs ?_⟩
  have hd := Removal.decays (P := P) hν hS hp
  have hcenter := Cap.Polar.centered hν hS hp (Cap.Polar.law hν hS hp hd hc)
  intro hP Δ hs' hc' τ ht hl hn U hu W hW ρ hρ x X r hv G K hD hy
  have h₁ := network hν hS hp hP Δ hs' hc' τ ht hl hn U hu W hW ρ hρ x X r K hD hy
  have h₂ := Edge.physical hν hS hp hP Δ hs' hc' τ ht hl hn U hu W hW ρ hρ x X r K hD hy
  have h₃ := Slice.physical hν hS hp hd hP Δ hs' hc' τ ht hl hn U hu W hW ρ hρ x X r K hD hy
  have h₄ := Congruence.physical hν hS hp hd hP Δ hs' hc' τ ht hl hn U hu W hW ρ hρ x X r K hD hy
  have h₅ := hcenter hP Δ hs' hc' τ ht hl hn U hu W hW ρ hρ x X r K hD hy
  have h₆ := he hP Δ hs' hc' τ ht hl hn U hu W hW ρ hρ x X r K hD hy
  have h₇ := ha hP Δ hs' hc' τ ht hl hn U hu W hW ρ hρ x X r K hD hy
  filter_upwards [h₃,h₄,h₅,h₆,h₇] with T hsep hlaw hpolar hend hprice t h
  obtain ⟨hpaid,hlisted⟩ := htest h
  obtain ⟨hest,hlink,hleaf,harc⟩ := hend t h.1
  obtain ⟨hrot,hleg,-⟩ := hlaw t h.1.1
  exact ⟨hlisted,harc,hpaid G _ _ h₁ h₂ (hsep t h.1.1) hest (hprice t)
    hrot hleg (hpolar t h.1) hlink hleaf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end
