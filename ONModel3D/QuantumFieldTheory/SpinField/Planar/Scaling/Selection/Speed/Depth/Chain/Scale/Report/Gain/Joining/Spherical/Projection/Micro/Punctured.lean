module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Commute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Translation

/-! Simultaneous scaling of the displacement avoids singular states and preserves the punctured limit. -/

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

theorem punctured_smul (hs : 0 < s) :
    Tendsto (fun z : Point 2 => s • z) (𝓝[≠] 0) (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_,?_⟩
  · have ht : Tendsto (fun z : Point 2 => s • z) (𝓝 0) (𝓝 (s • (0 : Point 2))) :=
      (continuous_id.const_smul s).tendsto _
    rw [smul_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact smul_ne_zero hs.ne' hz

theorem projected_point (w : Local X.F u) (hw : Plain w.val) :
    Tendsto (fun z : Point 2 => X.m.π (Mobius.Table.state K Δ
      (Mobius.Table.zoom Δ z 1 (graphAt w.val)))) (𝓝[≠] 0) (𝓝 (X.m.Q (point η w))) := by
  have ht := Coordinate.projected X w
  rw [atom_unmarked _ _ _ (Finset.sum_eq_zero fun i _ => hw i)] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end
