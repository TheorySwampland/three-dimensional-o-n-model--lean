module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Outlet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Stream.Law

/-! The unprojected singleton transfer uses the true graph
columns and the local linearized motion on the same lattice.
Its constants are independent of mesh size and stride. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {s r : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Patch

open Arm (Anchor)
variable {M : Model F} {K C δ : ℝ} {t ρ : Spacing}


open Atlas (Cell)
open Calibration.High
open Network.Eliminate (low)
open Network.Flow.Slot (Mass)
open Critical

variable {m : ℕ} {H : ℝ}
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η : Wide} (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "W" => Carrier.State E (N Graph)

set_option maxRecDepth 3000
set_option maxHeartbeats 800000

def highPrice (M : Model F) (K H C : ℝ) (t : Spacing) :=
  Stream.highCost X C (allowance M (X.m.a*X.F.ratio.val^3) t K (unitCost F t)) (Arm.budget M (X.m.a*X.F.ratio.val^3) 0) (capCost M K (X.m.a*X.F.ratio.val^3) H t)

def lowPrice (M : Model F) (K C : ℝ) (t : Spacing) :=
  Stream.lowCost X C (allowance M (X.m.a*X.F.ratio.val^3) t K (unitCost F t))

variable (h : Link M K (X.m.a*X.F.ratio.val^3) t n b m)
    (a : Outlet M K (X.m.a*X.F.ratio.val^3) H t (n*b)) (q : Outlet M K (X.m.a*X.F.ratio.val^3) H t n)
    (x : Cell (n*b)) (z : Point 2) {v : Table.Map X.F.Tone}

def edge (v : Table.Map X.F.Tone) (δ : ℝ) : W →L[ℝ] W :=
  Stream.transfer X (h.emit x δ) (h.climb x) (a.read x) (q.read (Cell.parent h.pos x)) z v m

theorem edge_pure (δ : ℝ) (y : E) :
    edge X h a q x z v δ (Carrier.pure y) =
      ((Acceleration.Shift.move z (X.arc (m+1) v y),Stream.emit X (h.emit x δ) v m (y,0)),0) :=
  Stream.transfer_pure ..

theorem high (hr : F.ratio.val = X.F.ratio.val)
    (hf : Stream.Fees X v C) (hw : Stream.Window X v (m+1))
    (hδ : 0 ≤ δ) (hd : δ ≤ 2) (y : W) (hy : X.m.Q y.1.1 = 0) :
    ‖edge X h a q x z v δ y‖ ≤ highPrice X M K H C t * (b:ℝ)^(-d) * ‖y‖ := by
  rw [h.steps,hr]
  exact Stream.high_bound X _ _ _ _ z hf hw (h.emit_bound x hδ hd) (h.climb_bound x)
    (a.bound x) (q.bound (Cell.parent h.pos x)) (a.past x) y hy

theorem low_bound (hf : Stream.Fees X v C) (hw : Stream.Window X v (m+1))
    (hδ : 0 ≤ δ) (hd : δ ≤ 2) (y : U) :
    ‖edge X h a q x z v δ (Carrier.pure (X.m.S y))‖ ≤
      lowPrice X M K C t * ‖Acceleration.motion X.m (m+1) y‖ :=
  Stream.low_bound X _ _ _ _ z hf hw (h.emit_bound x hδ hd) y

end Patch


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
