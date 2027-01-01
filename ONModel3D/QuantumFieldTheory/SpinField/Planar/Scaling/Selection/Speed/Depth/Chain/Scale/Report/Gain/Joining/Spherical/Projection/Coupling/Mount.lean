module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Reversal

/-! Every ordinary input letter has an explicit picture in its own
hemisphere. The readout uses the original unshrunk test on the ordinary side. -/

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

open Network.Eliminate (low)
open Calibration.High (Supply)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {k : Atlas.Column.Kit X.F u Δ η}
    {c : Atlas.Column.Selected X k} {sp : Spectrum Q Δ}
    (j : SeedPair M sp c s) (g : Arm.Geometry M K) (he : K = 4*M.radius)
    (l : Patch.Mesh M K n) (i : Cell n)

local notation "W" => Carrier.Common (Mass X.F u)
local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "i₀" => Orientation.choose i

local notation "σ" => (1/(n:ℝ))

def sideTable (i : Cell n) (L : Table.Map Graph) : Table.Map Graph :=
  if i.center ∈ Atlas.half then L else Unroll.reversed L

theorem side_eval (i : Cell n) (y : N Graph) (L : Table.Map Graph) :
    N.eval _ y (sideTable i L) = N.eval _ (Reflected.side i y) L := by
  unfold sideTable Reflected.side
  split
  · rfl
  exact Unroll.eval_reversed _ _

def stamped (i : Cell n) (y : Graph) : Graph :=
  if i.center ∈ Atlas.half then y else y.mirror

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem side_raw (i : Cell n) (y : Graph) :
    Reflected.side i (M.raw σ y) = M.raw σ (stamped i y) := by
  unfold Reflected.side stamped
  split
  · rfl
  exact Reflected.raw ..

def mountedGraph (w : Local X.F u) : Graph :=
  stamped i (realize (Anchor.cell i₀) (l.pitch g) (Micro.shrink s j.a w.val))

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem stamped_valid {y : Graph} (h : M.Valid Cell.center σ {i₀} y) :
    M.Valid Cell.center σ {i} (stamped i y) := by
  unfold stamped Orientation.choose at *
  split
  · rename_i hi
    rwa [ite_eq_left hi] at h
  rename_i hi
  rw [ite_eq_right hi] at h
  simpa only [Finset.image_singleton,Cell.mirror_mirror] using Reflected.cells h

include he in
theorem placed_valid (w : Local X.F u) (hw : Plain w.val) :
    M.Valid Cell.center σ {i} (mountedGraph j g l i w) := by
  let hm := j.mount g he l
  exact stamped_valid i (j.narrow.valid w (Anchor.cell i₀) hm.cube hm.chart hm.lattice hm.room hw)

def mounted : E →L[ℝ] N Graph :=
  (Reflected.side i).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((j.mount g he l).offer (Anchor.cell i₀))

theorem mounted_copy (w : Local X.F u) (hw : Plain w.val) :
    mounted j g he l i (Micro.copy j.C j.θ.val
      (Micro.small j.narrow.protect w j.scale.2 j.a j.narrow.small j.narrow.tuned hw)) =
        M.raw σ (mountedGraph j g l i w) := by
  change Reflected.side i ((j.mount g he l).offer _ _) = _
  rw [Footprint.Mount.copy _ _ _ _ _ _ _ hw,side_raw]
  rfl

theorem initial_read (x : U) (hx : j.Correct g he l i₀ δ x)
    (L : Table.Map (Local X.F u)) (T : Table.Map Graph)
    (h : ∀ w : Local X.F u, Plain w.val →
      N.eval _ (Slot.point η w) L =
        N.eval _ (((s/j.a.val)^δ)^w.val.1 • M.raw σ (mountedGraph j g l i w)) T) :
    N.eval _ (c.injection δ ((Micro.action sp p j.scale).symm x)) L =
      N.eval _ (Carrier.total (initial j g he l i δ x)) T := by
  rw [initial_total,← side_eval]
  refine hx.2.1 L (sideTable i T) fun w hw => ?_
  rw [side_eval,map_smul,side_raw]
  exact h w hw

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
