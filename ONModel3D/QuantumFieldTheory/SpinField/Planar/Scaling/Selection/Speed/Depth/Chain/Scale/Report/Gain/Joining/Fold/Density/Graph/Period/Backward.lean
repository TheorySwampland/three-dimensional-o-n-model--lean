module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Motion

/-! Keep the backward table as a single sequence. Its residue classes have the same drift multiplier after bounded linear assembly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period

open Filter Asymptotics Finset Meet Selection.Path Selection.Path.Series Network
open Move Lag
open Lag.Ordinary (Light Encodes)
open Meet.Weight (actual)
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)
open scoped Topology

variable {σ : Type*} {f : Filter σ} {l : Filter ℕ} {w J : ℕ → ℝ}
    {b : ℕ} {s t i : σ → ℕ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} {Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {v : Family ℕ X X} {p q : Family ℕ X Y}
    {d : ℕ → X} {y : σ → X}

variable {k : ℕ}

theorem negative_half [CompleteSpace Y] (m : Clock.Motion l w J k R d v)
    (hp : BoundedCoeff l p) (htp : Translates l w d p (fun t => p (t+1))) (hk : k ≠ 0) :
    ∃ P, Encodes k (lagCut w J (Ordinary.action R p)) P ∧ BoundedCoeff l P ∧
      Modulo l w v P (Move.read (Ordinary.repeated k) p) := by
  obtain ⟨P,he,hb,_,hm⟩ := m.encoded hk hp htp
  refine ⟨P,he,hb,?_⟩
  have h := full_modulo m.positive hk he hm
  rwa [lagCut_zero,Ordinary.action_zero] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
