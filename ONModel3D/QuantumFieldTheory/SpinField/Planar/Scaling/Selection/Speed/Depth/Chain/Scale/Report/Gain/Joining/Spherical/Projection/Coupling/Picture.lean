module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Pair

/-! The mounted seed takes the same internal sign in the ordinary
and spherical coordinates. Moving its pins does not change the sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Atlas (Cell)
open Mixed (Graph)
open Critical (Spacing)
open Letter.Period.Magnetic
open Footprint (realize SeedPair)
open Network.Flow.Slot (Mass Local)
open Mark (negative)
open Mark.Orbit (polarity push)
open scoped Classical Topology
open Filter

variable {κ : Type} {F F' : Frame κ} {M : Model F}
    {δ K u s C ε : ℝ} {ρ : Spacing} {n : ℕ} {v : Atlas.Space}

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem sign_realize (z : Anchor v) (ρ : Spacing) (w : Flow.Family) :
    polarity negative (realize z ρ w).word = polarity negative w := by
  rw [polarity,polarity]
  refine Finset.prod_congr (show _ = (Finset.univ : Finset (Fin w.1)) from rfl) fun i _ => ?_
  change (if (Placement.shift z.center ((w.2 i).scale ρ)).marks = 0 then
    negative.sign (Placement.shift z.center ((w.2 i).scale ρ)).pin.2.2 else 1) = _
  rw [Placement.marks_shift,Item.marks_scale]
  cases w.2 i <;> rfl

theorem send_sign (z : Anchor v) (l : ℝ) (ρ : Spacing) (e : Footprint.Price M F' C ε)
    (y : Mass F' u) :
    Polarity.neg (Footprint.send z u l ρ e y) = Footprint.send z u l ρ e (push negative y) := by
  apply N.ext
  intro L
  simp only [Polarity.neg,Footprint.send,N.eval_push,Mark.Orbit.eval_push]
  refine congrArg (N.eval _ y) (Table.ext fun w => ?_)
  simp only [N.pull_apply,Mark.Orbit.pull_at,Coordinate.turn_neg,id_eq,Function.comp_apply]
  rw [mul_left_comm]
  exact congrArg (· * _) (sign_realize z ρ w.val)

open Network.Eliminate (low)
open Calibration.High (Supply)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {k : Atlas.Column.Kit X.F u Δ η}
    {c : Atlas.Column.Selected X k} {sp : Spectrum Q Δ}
    (j : SeedPair M sp c s)

theorem picture_sign (h : ∀ w : Mass X.F u,
    X.m.Q (push negative w) = Coordinate.spin sp p (X.m.Q w)) :
    ∀ᶠ δ in 𝓝 Δ, ∀ (g : Arm.Geometry M K) (he : K = 4*M.radius)
      (n : ℕ) (l : Patch.Mesh M K n) (i : Cell n) (x : low Q Δ p),
    Polarity.neg (j.picture g he l i δ x) = j.picture g he l i δ (Coordinate.spin sp p x) := by
  filter_upwards [j.prepare] with δ hd g he n l i x
  rw [Footprint.SeedPair.picture,Footprint.Mount.packet,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,Footprint.Mount.offer,send_sign,hd.2 h]

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
