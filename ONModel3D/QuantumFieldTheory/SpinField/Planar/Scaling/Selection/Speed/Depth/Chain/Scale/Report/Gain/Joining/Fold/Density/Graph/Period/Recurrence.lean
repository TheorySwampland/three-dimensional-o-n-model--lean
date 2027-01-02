module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Lift

/-! Both measured half-lines share the true row at time zero. At every block size their discounted arrays solve the forward and backward equations in the bounded drift ideal. -/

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

variable {l : Filter ℕ} {w J : ℕ → ℝ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} {Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {v : Family ℕ X X} {p q : Family ℕ X Y}
    {d : ℕ → X}

open Secant (derivative)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace Y] [CompleteSpace X] [CompleteSpace G]
    {U : Family ℕ X (X →L[ℝ] Y)} {T : Y →L[ℝ] G}
    {M : Family ℕ X (G →L[ℝ] G)}

local notation "jac" => Series.identity ℕ X X + derivative v
local notation "period" => Series.identity ℕ X G + M
local notation "R₀" => outer_response T U
local notation "Z" => projected w J R T U

variable (m : ∀ k, Clock.Motion l w J k R d v) (hf : Forward l w J R v)
    (hU : BoundedCoeff l U) (ht : Translates l w d U (fun s => U (s+1)))
include m hf hU ht
set_option maxHeartbeats 3300000
set_option maxRecDepth 4096

local notation "mulSeq" => Clock.lift (ContinuousLinearMap.compL ℝ X G G)

theorem recurrence (hM : BoundedCoeff l M)
    (he : Modulo l w v (R₀ ⋄ (jac)) ((period) ⋄ R₀)) :
    Close l w (Z 0) R₀ ∧ ∀ k : ℕ, k ≠ 0 →
      ∃ A B, Encodes k (fun i => Z (i:ℤ)) A ∧ Encodes k (fun i => Z (-(i:ℤ))) B ∧
        BoundedCoeff l A ∧ BoundedCoeff l B ∧
        Modulo l w v (Move.read (Fold.advance k) A) (Series.product mulSeq (period) A) ∧
        Modulo l w v B (Series.product mulSeq (period) (Move.read (Fold.advance k) B)) := by
  refine ⟨projected_zero,?_⟩
  intro k hk
  obtain ⟨A,hA,ha⟩ := (projected_frame m hf hU ht T true).left k hk
  obtain ⟨B,hB,hb⟩ := (projected_frame m hf hU ht T false).left k hk
  have hp := projected_shift (T := T) (M := M) m hf hU ht hM he true
  have hn := projected_shift (T := T) (M := M) m hf hU ht hM he false
  exact ⟨A,B,hA,hB,ha,hb,
    hp.modulo hk (hA.advance hk) (Clock.lift_encoded _ _ hA),
    hn.modulo hk hB (Clock.lift_encoded _ _ (hB.advance hk))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
