module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Printed

/-! The low query intertwines the internal reversal. First use
the translated graph inside the punctured chart, then pass to
the center and finally to arbitrary graph measures. -/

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
open Letter.Packet.Field.Annulus.Symmetry (action halfTurn action_starProjection)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace

variable (s : Spectrum Q Δ) {b : Book κ} {J : Mark.Space ℝ →ₗ[ℝ] ℝ}
    (he : X.F.ends = b.ends) (h : Mark.Agrees J (normalizedKernel Q) Δ) (hs : Mark.Similar J)
    (hi : Mark.Orbit.Invariant b ℝ) (hg : Mark.Keeps J negative)

theorem commutes (y : space Q Δ) :
    spin s p (X.m.π y) = X.m.π (action s.system s.orthogonal halfTurn y) := by
  apply Subtype.ext
  rw [X.projection,spin_apply]
  exact action_starProjection s.system s.orthogonal p halfTurn y

include he h hs hi hg

theorem atomic_spin (w : Local X.F u) :
    X.m.Q (Mark.Orbit.push negative (atom X.m.a η w)) = spin s p (X.m.Q (atom X.m.a η w)) := by
  rw [atomic_sign,map_smul]
  have ht := projected X w
  refine tendsto_nhds_unique (ht.const_smul (Mark.Orbit.polarity negative w.val))
    (((spin s p).continuous.tendsto _).comp ht |>.congr' ?_)
  filter_upwards [punctured X w] with z hz
  rw [Function.comp_apply,commutes X s,reverse_state s hz,flip X he h hs hi hg w z,
    map_smul,map_smul]

theorem equivariant (x : E) :
    X.m.Q (Mark.Orbit.push negative x) = spin s p (X.m.Q x) := by
  refine ext_inner_left ℝ fun y => ?_
  let L := innerSL ℝ y
  refine congrFun (atomic X (signed X (tested X L)) (tested X (L.comp (spin s p))) ?_) x
  intro w
  exact congrArg L (atomic_spin X s he h hs hi hg w)

theorem fit (hp : 0 ≤ p) {ε : ℝ} (hε : ε^2 = 1) :
    ((graph X s (physical_even X he h hs hi hg)).projection ε hε).Fits
      ((radial s hp).projection ε hε) X.m.Q :=
  Signed.Data.fit _ ε _ hε X.m.Q (equivariant X s he h hs hi hg)
    (mass_eq X s hp) (empty X s hp)

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
