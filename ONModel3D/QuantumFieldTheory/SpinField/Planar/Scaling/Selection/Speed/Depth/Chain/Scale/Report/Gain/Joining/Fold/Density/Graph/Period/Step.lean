module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Transport

/-! Apply the measured period relation to the projected column before solving for either signed orbit. -/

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

theorem projected_shift (hM : BoundedCoeff l M)
    (he : Modulo l w v
      (outer_response T U ⋄ (Series.identity ℕ X X + derivative v))
      ((Series.identity ℕ X G + M) ⋄ outer_response T U))
    (up : Bool) :
    Parallel l w v (fun i => Z (time up (dst up i)))
      (fun i => (period) ⋄ Z (time up (src up i))) := by
  refine transport_index (D := jac) (H := period) (U₀ := R₀)
    (A := slope w J R up) (Z₁ := fun i => Z (time up i))
    (m 1).positive up ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact bounded_add bounded_identity (bounded_deriv (m 1).bounded)
  · exact bounded_add bounded_identity hM
  · exact chain_bounded (bounded_constant T) hU
  · exact slope_bound (w := w) (J := J) (m 1).growth up
  · exact he
  · exact projected_frame m hf hU ht T up
  exact slope_shift m hf up

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
