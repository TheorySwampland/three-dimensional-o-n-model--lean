module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Linear

/-! The derivative of the translated argument remains on the right of both columns. This makes the same middle-row comparison valid on both complete half-lines. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current

open Filter Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant
open Network.Flow (Frame Wide)
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400


open Meet.Resolvent (Sequence)
open Period (Parallel Stacked projected slope)
variable {X V G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w J : ℕ → ℝ} {d : ℕ → X} {v : Family ℕ X X}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {U : Family ℕ X (X →L[ℝ] V)} {K : V →L[ℝ] G}
    {P : Family ℕ X (G →L[ℝ] V)} {θ : ℝ}

local notation "Z" => projected w J R K U
local notation "D" => projected w J R (ContinuousLinearMap.id ℝ V) U
variable (m : ∀ k, Lag.Clock.Motion l w J k R d v) (hf : Period.Forward l w J R v)
    (hU : BoundedCoeff l U) (ht : Translates l w d U (fun s => U (s+1)))
    (hP : BoundedCoeff l P) (he : Modulo l w v U (P ⋄ outer_response K U))
include m hf hU ht hP he

theorem comparison (up : Bool) :
    Parallel l w v (fun i => D (Period.time up i))
      (fun i => P ⋄ Z (Period.time up i)) := by
  have hw := (m 1).positive
  have hS := Period.slope_bound (w := w) (J := J) (m 1).growth up
  have h₁ := Period.projected_frame m hf hU ht (ContinuousLinearMap.id ℝ V) up
  have h₂ := Period.projected_frame m hf hU ht K up
  have hR : BoundedCoeff l (outer_response K U) := chain_bounded (bounded_constant _) hU
  have hD : BoundedCoeff l (outer_response (ContinuousLinearMap.id ℝ V) U) :=
    chain_bounded (bounded_constant _) hU
  have h₀ := ((identity_ok.after U).modulo v).trans he
  have hc := Parallel.constant hw hD (chain_bounded hP hR) h₀
  have hp := Stacked.constant hP
  refine h₁.trans ((hc.chain hS.refl).trans ?_)
  exact (Parallel.assoc hw hp (Stacked.constant hR) hS).trans (hp.refl.chain h₂.symm)

theorem encoded (hθ : θ ∈ Set.Ioo (0:ℝ) 1) :
    ∃ A B, Shift.Encoded θ D A ∧ Shift.Encoded θ (fun j => P ⋄ Z j) B ∧
      BoundedCoeff l A ∧ BoundedCoeff l B ∧ Modulo l w v A B :=
  Shift.signed (m 1).positive hθ (comparison m hf hU ht hP he true)
    (comparison m hf hU ht hP he false)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current
end
