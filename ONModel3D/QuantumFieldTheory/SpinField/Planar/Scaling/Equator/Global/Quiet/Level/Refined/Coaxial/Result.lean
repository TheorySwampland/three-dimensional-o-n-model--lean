module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Bill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Angle.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Delay.Result

/-! The physical source admits the separated arc estimate at all sufficiently large cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Critical Critical.Interaction Filter MeasureTheory NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}

theorem valid : Valid := by
  intro E C β θ a b U u s t ε g X Y Q T V M N p h
  refine ⟨p,h,fun _ hr _ hz hb => p.positive hr hz hb,fun _ hr _ hd => p.left hr hd,
    fun _ hr _ hd => p.right hr hd,?_⟩
  intro r hr z hz
  obtain ⟨hm,hn,_,hv⟩ := p.delay hr hz
  exact ⟨hm,hn,hv⟩

theorem arcPrice (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (he : OnSource hν hS hp P (fun G ξ _ _ => Terminal.Target G ξ)) :
    OnSource hν hS hp P (fun G ξ _ _ => ∀ᶠ T in atTop, ∀ t, Bow.Fan.ArcPrice G (ξ T) t) := by
  intro hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ y X r ha G K hD hY
  filter_upwards [source hν hS hp he hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ y X r K hD hY]
    with t hm
  exact Sector.arcPrice hm.vacuum hm.frame (hm.prices valid Pencil.shapes)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
