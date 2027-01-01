module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Clean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Dual

/-! Forget the units of each magnetic leg before evaluating the
printed book. This retains the internal sign identity as an
identity of polynomials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Critical Network Network.Flow
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Network.Flow.Slot (Local Line point)
open Calibration.High
open scoped Ring

namespace Coordinate

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
local notation "W" => Table.Map X.F.Tone

open Equator.Rigid (normalizedKernel)
open Acceleration.Graph (program program_succ unitStep listing)
open Network.Mobius (Ball Outer)
open Network.Mobius.Table (Converges Kit zoom stretch zoom_zero symmetric)
local notation "K" => normalizedKernel Q
local notation "r₀" => Network.Mobius.Table.unit

open Acceleration
open Acceleration.Graph (Related displace)
open Network.Mobius (Inner)
open Network.Mobius.Table (Clean clean_mono clean_push clean_finite)
local notation "graphAt" => Acceleration.Graph.table K Δ X.k X.F

open Mark (Book negative)
open Speed.Depth.Radial.Magnetic.Word

variable {b : Book κ} {J : Mark.Space ℝ →ₗ[ℝ] ℝ}
    (he : X.F.ends = b.ends) (h : Mark.Agrees J (normalizedKernel Q) Δ) (hs : Mark.Similar J)

include he h hs

set_option maxHeartbeats 800000 in
theorem encode (w : Local X.F u) :
    Mark.encode Δ (b.state J X.m.D.toLinearMap X.F w.val) = graphAt w.val := by
  have ha := X.h.fit
  have hx : Diagram.Valid X.F.protect B (Mark.Tree.data w.val) :=
    valid_draw ha.one X.F.ratio_ge ha.ratio (P := kinds w.val) (fun _ => rfl) w.property.1
  rw [Mark.Book.state,Mark.Book.code,Cut.Scheme.program,Diagram.Forest.roots,
    Mark.Source.merge,map_prod (Mark.encode Δ),Acceleration.Graph.table,Mark.Tree.merge]
  obtain ⟨_,m⟩ := Geometry.margin b.inner b.outer
  exact prod_congr rfl fun i _ => Mark.Book.encode_branch m ha hx he X.valid.prints
    X.valid.linear.dual h hs _ i (card_le_univ _)

theorem flip (hi : Mark.Orbit.Invariant b ℝ) (hg : Mark.Keeps J negative)
    (w : Local X.F u) (z : Point 2) :
    reverse (zoom Δ z 1 (graphAt w.val)) =
      Mark.Orbit.polarity negative w.val • zoom Δ z 1 (graphAt w.val) := by
  have hd := h.real_dual X.valid X.m.control.dual'
  have hv : Mark.Orbit.permute negative w.val = w.val := congrArg Subtype.val (turn_neg w)
  have hw := Mark.Book.sign_state X.h.fit w.property he hd hs hi hg
  rw [← encode X he h hs w,reverse_word,hw,hv,map_smul,map_smul]
  rfl

theorem physical_even (hi : Mark.Orbit.Invariant b ℝ) (hg : Mark.Keeps J negative) :
    Even X :=
  even X he (h.real_dual X.valid X.m.control.dual') hs hi hg
    (Mark.Book.printed_reference X.h.fit he X.valid.prints X.valid.linear.dual h hs)

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
