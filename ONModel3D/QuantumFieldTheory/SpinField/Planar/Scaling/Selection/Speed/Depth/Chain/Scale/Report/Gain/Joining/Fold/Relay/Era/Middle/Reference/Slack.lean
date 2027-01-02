module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Applied
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Price.Window

/-! A measurement at higher precision and on a wider region gives the required estimates on the original region, with exactly the same reader. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference

open Network Density.Graph
open Network.Flow (Frame Tuning Wide)
open Network.Flow.Mark (Book Space)
open WordJet (Direction)
open Selection.Path.Series Meet.Resolvent
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ X : Type} [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Frame κ} {o : F.Tables} {α : Wide} {w : ℕ → ℝ}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Family ℕ X (Table.Map F.Tone)} {t : F.Tone} {b : Book κ}
    {L : Space Direction →ₗ[Direction] Direction}
    {k s M M' j P : ℕ} {x : X} {ε d B B' : ℝ} {y : Point 2}

theorem weaken (h : Measure.Applied w b L o α R p s x k M' t ε j y d B' P)
    (hw : w s ∈ Set.Icc (0:ℝ) 1) (hM : M ≤ M') (hB : B ≤ B') :
    Measure.Applied w b L o α R p s x k M t ε j y d B P := by
  have he := pow_le_pow_of_le_one hw.1 hw.2 hM
  constructor
  · intro v t' hv
    obtain ⟨L',ha,hr⟩ := h.ordinary v t' (Limb.Match.widen hv hB)
    exact ⟨L',ha,fun n hn => le_trans (hr n hn) he⟩
  intro v t' z a hv
  obtain ⟨L',ha,hr⟩ := h.moved v t' z a (Limb.Match.widen hv hB)
  exact ⟨L',ha,fun n hn => le_trans (hr n hn) he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference
end
