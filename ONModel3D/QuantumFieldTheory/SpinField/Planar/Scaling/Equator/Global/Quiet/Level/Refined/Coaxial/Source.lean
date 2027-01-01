module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Rigid.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Removal.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Lens.Result

/-! Standard cap prices, rigid covariance and the two hinge prices hold on the same source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Critical Critical.Interaction Filter MeasureTheory NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}

theorem source (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (he : OnSource hν hS hp P (fun G ξ _ _ => Terminal.Target G ξ)) :
    OnSource hν hS hp P (fun G ξ _ _ => ∀ᶠ T in atTop, Inputs G ξ T) := by
  have hv : OnSource hν hS hp P (fun G _ _ _ => Pencil.VacuumPrice G) := by
    intro hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ y X r ha G K hD hY
    exact Pencil.price
      (Edge.physical_lens hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ y X r K hD hY)
  have hf := Pencil.physical hν hS hp Pencil.shapes hv (Removal.decays hν hS hp) he
  intro hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ y X r ha G K hD hY
  exact inputs
    (Wing.actual hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ y X r K hD hY)
    (Stack.Rigid.physical hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ y X r K hD hY)
    (hf hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ y X r K hD hY)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
