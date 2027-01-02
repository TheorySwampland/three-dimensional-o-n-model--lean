module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Mount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Price

/-! Charge an existing mounted seed at an intermediate width. Changing the loss leaves its coordinates, poles, graph and selected diagram unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Projection.Registration
open Spherical.Projection.Registration.Arm (Anchor)
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Critical (Spacing)
open Letter.Period.Magnetic (N)
open Spherical.Projection.Footprint (realize SeedPair)
open Network.Flow.Slot (Mass Local)
open Mark (negative)
open Mark.Orbit (polarity push)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology
open Filter Finset

variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {δ K u s : ℝ} {θ : Wide} (ht : M.loss ≤ θ.val)

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

open Network.Eliminate (low)
open Calibration.High (Supply)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {k : Atlas.Column.Kit X.F u Δ η}
    {c : Atlas.Column.Selected X k} {sp : Spectrum Q Δ}
    (j : SeedPair M sp c s) (g : Arm.Geometry M K) (he : K = 4*M.radius)
    (l : Patch.Mesh M K n) (i : Cell n)
    (hw : 32^3*θ.val ≤ j.θ.val)
local notation "U" => low Q Δ p
local notation "σ" => 1/(n:ℝ)

def model (ht : M.loss ≤ θ.val) : Model F :=
  { M with loss := θ.val, loss_pos := M.loss_pos.trans_le ht }

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem geometry (ht : M.loss ≤ θ.val) (g : Arm.Geometry M K) :
    Arm.Geometry (model ht) K :=
  ⟨g.large,g.long,g.pos,g.surround,g.fit⟩

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem mesh (ht : M.loss ≤ θ.val) (l : Patch.Mesh M K n) : Patch.Mesh (model ht) K n :=
  ⟨l.pos,l.lattice,l.radius,l.cap,l.short⟩

def widen (ht : M.loss ≤ θ.val) (j : SeedPair M sp c s) (hw : 32^3*θ.val ≤ j.θ.val) :
    SeedPair (model ht) sp c s where
  a := j.a
  narrow := ⟨j.narrow.protect,j.narrow.period,j.narrow.tiny,j.narrow.small,j.narrow.short,
    j.narrow.tuned⟩
  C := j.C
  θ := j.θ
  fee := ⟨j.fee.ratio,j.fee.cost,hw⟩
  cost := j.cost
  wide := j.wide
  scale := j.scale
  sample := j.sample
  analytic := j.analytic
  project := j.project
  prepare := j.prepare

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem actual_price (g : Graph) (r : ℝ) : (model ht).price r g = Surface.price M r θ g := rfl

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem actual_raw (g : Graph) (r : ℝ) :
    (model ht).raw r g = Surface.price M r θ g • N.dirac g := rfl

theorem actual_graph (w : Local X.F u) :
    Coupling.mountedGraph (widen ht j hw) (geometry ht g) (mesh ht l) i w =
      Coupling.mountedGraph j g l i w := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
