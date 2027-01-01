module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Punctured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Vacuum

/-! The change of microscopic units on every ordinary graph induces the single invertible radial map on the low coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro


open Filter Critical Network Network.Flow
open Network.Flow.Slot (Local point)
open Network.Eliminate (low)
open Calibration.High (Supply atom atom_unmarked)
open Equator.Rigid (normalizedKernel)
open QFTInfra.Foundation (Point)
open Stress.Insertion.Radial (UnitRadius)
open scoped Topology

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u s : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "K" => normalizedKernel Q
local notation "graphAt" => Acceleration.Graph.table K Δ X.k X.F

set_option maxHeartbeats 1000000 in
theorem dilate (h : Spectrum Q Δ) (hs : UnitRadius s) (w : Local X.F u)
    (a : Spacing) (ha : a.val ≤ s) (ht : ∃ l : ℤ, a.val = X.F.period^l)
    (hw : Plain w.val) :
    X.m.Q (((s/a.val)^Δ)^w.val.1 •
      point η (small (zero_le_one.trans X.h.fit.one) w hs.2 a ha ht hw)) =
    action h p hs (X.m.Q (point η w)) := by
  let v := small (zero_le_one.trans X.h.fit.one) w hs.2 a ha ht hw
  have hl := ((projected_point X v (plain s a w.val)).comp
    (punctured_smul hs.1)).const_smul (((s/a.val)^Δ)^w.val.1)
  have hr := ((action h p hs).continuous.tendsto _).comp (projected_point X w hw)
  rw [map_smul]
  refine tendsto_nhds_unique hl (hr.congr' ?_)
  filter_upwards [Coordinate.punctured X w] with z hz
  rw [Function.comp_apply,Function.comp_apply,commute,
    ← Mobius.Table.state_stretch h.system.geometry.conformal h.system.geometry.bounded hs hz,
    ← map_smul,← map_smul]
  exact congrArg (fun t => X.m.π (Mobius.Table.state K Δ t))
    (moved X.h.fit w hs.2 a ha ht hw z).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end
