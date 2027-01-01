module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Stream.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Band.Geometry

/-! The single-cell linear transition on the common carrier. All
components use the same chart and the same one-dimensional stream
from the measured station. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Registration
open Atlas (Cell)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Critical (Spacing)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {F : Frame κ} {M : Model F} {K τ H : ℝ} {s : Spacing} {n b m : ℕ}
    (X : Supply κ Q Δ p d u η)
    (h : Patch.Link M K τ s n b m)
    (q : ∀ x : Cell (n*b), Patch.Station M Cell.center x H)
    (v : Table.Map X.F.Tone) (δ : ℝ)

local notation "W" => Carrier.Common (Mass X.F u)
local notation "U" => low Q Δ p
local notation "E" => Mass X.F u
local notation "ε" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def stepAt (x : Cell (n*b)) : W →L[ℝ] W :=
  Carrier.step (h.scan x (q x) δ)
    (Stream.localMap X (Band.shift K (Cell.parent h.pos x) x) v m)
    (Stream.emit X (h.emit x δ) v m) (h.climb x)

theorem total_step (x : Cell (n*b)) (y : W) :
    Carrier.total (stepAt X h q v δ x y) =
      Stream.emit X (h.emit x δ) v m (y.1.1,h.scan x (q x) δ y.2) +
        h.climb x (Carrier.total y) := by
  change _ + h.climb x y.2 = _ + h.climb x (y.1.2 + y.2)
  rw [map_add,← add_assoc]
  rfl

variable (S : low Q Δ p →L[ℝ] Mass X.F u) (P : Finset (Cell (n*b)) → N Graph →L[ℝ] low Q Δ p)
    (P' : Finset (Cell n) → N Graph →L[ℝ] low Q Δ p)

def point (x : Cell (n*b)) : W →L[ℝ] W :=
  (fromFace S P' (Cell.parent h.pos x)).comp
    ((stepAt X h q v δ (Orientation.choose x)).comp (toFace S P x))

theorem point_apply (x : Cell (n*b)) (y : W) :
    point X h q v δ S P P' x y =
      fromFace S P' (Cell.parent h.pos x)
        (stepAt X h q v δ (Orientation.choose x) (toFace S P x y)) := rfl

theorem point_total (x : Cell (n*b)) (y : W) :
    Carrier.total (point X h q v δ S P P' x y) =
      Reflected.side x (Carrier.total (stepAt X h q v δ (Orientation.choose x)
        (toFace S P x y))) := by
  rw [point_apply,fromFace_total,Reflected.side_parent]

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
