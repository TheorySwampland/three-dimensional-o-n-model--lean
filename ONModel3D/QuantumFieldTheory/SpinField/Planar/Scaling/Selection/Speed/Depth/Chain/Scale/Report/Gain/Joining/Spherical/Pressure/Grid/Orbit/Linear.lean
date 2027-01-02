module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Direction

/-! The two mirrored branches are interchanged on each elementary vector.
Their average has exactly the required spatial symmetry at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit

open Finset Atlas Pressure.Geometry
open Spherical.Projection
open Spherical.Projection.Carrier
open scoped Classical
open Network.Flow
open Spherical.Projection.Registration (Model)
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}

set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 120000

local notation "W₀" => Carrier.Common E
local notation "σ" => (1/((n*b:ℕ):ℝ))
local notation "ρ" => (1/(n:ℝ))
open Reference Translation.Vacuum
open Reflected (reflect)
local notation "Φ" => (Reflected.change (E := E) Reflected.action)

variable {s : Step M E U n b ha k c D B p δ R Z H L C}
    {i : Finset (Cell (n*b))}
attribute [local irreducible] Geometry.source Cost.Stage.dispatch
namespace Step

variable [CompleteSpace E]

def branch (s : Step M E U n b ha k c D B p δ R Z H L C) (e : Bool) :=
  ((s.q.branch s.a e).transition s.x s.y s.m s.he).derivative 0

theorem mean (s : Step M E U n b ha k c D B p δ R Z H L C) :
    s.derivative = (2:ℝ)⁻¹ • (s.branch false + s.branch true) :=
  s.q.paired_derivative s.x s.y s.a s.m s.he

end Step

namespace Mirrored

variable [CompleteSpace E] (h : Mirrored s)
include h

theorem branch_put (e : Bool) (hi : i ∈ active (n*b) A ha) (z : W₀) :
    (spatial n ha E).isometry (s.branch e (put ha i z)) =
      s.branch (!e) ((spatial (n*b) ha E).isometry (put ha i z)) := by
  rw [spatial_put hi,Step.branch,Step.branch,
    (s.q.branch s.a e).derivative_put s.x s.y s.m s.he hi z,
    (s.q.branch s.a (!e)).derivative_put s.x s.y s.m s.he (mirror_live hi),
    spatial_put (target_live (Draw.stage s.w s.a e) hi),h.target e (active_connected _ hi).1,
    h.operator e hi]

theorem branch (e : Bool) (v : Body (n*b) ha (W₀)) :
    (spatial n ha E).isometry (s.branch e v) =
      s.branch (!e) ((spatial (n*b) ha E).isometry v) := by
  rw [← (canvas (n*b) ha).assemble ℝ (fun _ => W₀) v]
  simp only [map_sum]
  exact sum_congr rfl fun _ hi => h.branch_put e hi _

theorem derivative (v : Body (n*b) ha (W₀)) :
    (spatial n ha E).isometry (s.derivative v) =
      s.derivative ((spatial (n*b) ha E).isometry v) := by
  rw [s.mean,_root_.smul_apply,_root_.smul_apply,_root_.add_apply,_root_.add_apply,
    map_smul,map_add,h.branch false,h.branch true]
  exact congrArg ((2:ℝ)⁻¹ • ·) (add_comm _ _)

end Mirrored

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit
end
