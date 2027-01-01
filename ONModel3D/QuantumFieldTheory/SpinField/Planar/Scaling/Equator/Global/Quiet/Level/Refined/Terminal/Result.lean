module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Cost.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Leaf.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Link.Bound

/-! All terminal estimates hold on the same selected physical entropy table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open UniqueCFT.Modular.Inclusion (Ground)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}

theorem Cost.Pairs.target {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {G : Ground H} {ξ : ℝ → H} (h : Cost.Pairs G ξ) :
    Target G ξ := by
  filter_upwards [h] with T hT t ht
  have hd := hT t ht
  obtain ⟨_,_,_,g⟩ := Port.ticket hd
  exact ⟨hd.single,g.links,g.leaves,g.arc⟩

theorem target (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G ξ _ _ => Target G ξ) := by
  intro hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r h G K hD hY
  exact (Cost.actual hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY).target

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
