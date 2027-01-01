module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Printed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Probe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Test a reversed measure against each of the outer templates at the base law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity

open Network Network.Flow Critical
open Eliminate (Label low averaged)
open Mark (negative)
open Mark.Orbit (polarity push)
open Slot (Local Mass Line)
open Equator.Rigid (normalizedKernel)
open Calibration.High (Supply)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p₀ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)
    (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p₀))
    {b : Mark.Book κ} {J : Mark.Space ℝ →ₗ[ℝ] ℝ}
    {c : κ → Label b.lo b.hi →₀ ℝ} {r : κ → Mobius.Table.Outside →₀ ℝ}
    (he : X.F.ends = b.ends) (hc : b.left = averaged s.system s.orthogonal e c)
    (hr : b.right = averaged s.system s.orthogonal e r)
    (h : Mark.Agrees J (normalizedKernel Q) Δ) (hs : Mark.Similar J)
    (hi : Mark.Orbit.Invariant b ℝ) (hg : Mark.Keeps J negative)

local notation "E" => Mass X.F u

include he h hs hi hg

set_option maxHeartbeats 800000 in
theorem socket (j : Fin X.F.ends.count) (x : E) :
    let O := X.F.topWord j Frame.unit.2
    let R := Slot.pairing X.h.fit.one X.h.upper η O X.o X.base
    R (push negative x) = (-1:ℝ)^O.1 * R x := by
  intro O R
  have ht : Tested R := ⟨_,fun _ => rfl⟩
  refine congrFun ((Coordinate.signed X ht).ext_point η (ht.mul ((-1:ℝ)^O.1)) fun w => ?_) x
  have hD := h.real_dual X.valid X.m.control.dual'
  let D := X.m.D.toLinearMap
  have ho := Mark.Book.top_remote X.h.fit X.c j
  have hp := Mark.Book.printed_reference X.h.fit he X.valid.prints X.valid.linear.dual h hs
  have hl := ho.join X.h.fit X.h.upper w.property
  have hv := Slot.tuned_join X.F ho.tuned w.property.2.1
  have heq : R (Slot.point η w) =
      X.m.a^count (join O w.val).2 * Mark.view J O (b.state J D X.F w.val) := by
    unfold R O
    rw [Slot.pairing_point,Supply.base,X.F.put_slice,X.stable η,Calibration.High.weight,
      b.state_eq J D hp hl hv,b.socket_read J D X.h.fit X.h.upper ho w.property
        (b.socket_plain J D X.h.fit ho (X.F.topWord_plain j _))]
  have hf := view_sign hg O (b.state J D X.F w.val)
  have hw : Mark.Orbit.permute negative w.val = w.val := congrArg Subtype.val (Coordinate.turn_neg w)
  rw [Mark.Book.sign_state X.h.fit w.property he hD hs hi hg,hw,map_smul,smul_eq_mul] at hf
  rw [Mark.Orbit.push_point,Coordinate.turn_neg,map_smul,smul_eq_mul,heq,mul_left_comm]
  change polarity negative w.val * Mark.view J O (b.state J D X.F w.val) =
    (-1:ℝ)^O.1 * Mark.view J O (b.state J D X.F w.val) at hf
  rw [hf,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end
