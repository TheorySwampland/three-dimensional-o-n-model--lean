module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Association

/-! Project all inserted samples with the measured outer map. The one-step period relation then transports the entire discounted family in either direction. -/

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
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

omit [CompleteSpace X] in
theorem projected_frame (T : Y →L[ℝ] G) (up : Bool) :
    Parallel l w v (fun i => projected w J R T U (time up i))
      (fun i => outer_response T U ⋄ slope w J R up i) := by
  let a := m 1
  have hb := slope_bound (w := w) (J := J) a.growth up
  have hT : Stacked l (fun _ : ℕ => Move.fixed X T : ℕ → Family ℕ X (Y →L[ℝ] G)) :=
    Stacked.constant (bounded_constant _)
  have he := parallel_sample m hf hU ht up
  rw [projected_eq]
  exact (hT.refl.chain (he.chain hb.refl)).trans (Parallel.assoc a.positive hT he.right hb).symm


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
