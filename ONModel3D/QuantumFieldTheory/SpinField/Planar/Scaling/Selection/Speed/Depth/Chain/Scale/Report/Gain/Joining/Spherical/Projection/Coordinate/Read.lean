module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Shift

/-! A graph with a letter at the coordinate center can be read
as the limit of projected ordinary states. This assertion uses
only the low coordinates; it does not assert convergence of the
translated measures in total variation. -/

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

theorem line (w : Local X.F u) (n : ℕ) :
    Tendsto (fun z : Point 2 => X.m.r ((X.m.a • X.h.advance n)
      (Shift.move z (atom X.m.a η w)))) (𝓝 0)
      (𝓝 (X.m.r ((X.m.a • X.h.advance n) (atom X.m.a η w)))) := by
  have hv := Acceleration.model X
  have hh := (read_limit X (translated X w) n).const_smul ((X.m.a*B^3)^(n+1))
  have he : Related K Δ X.k X.m.a η (fun _ => True) (atom X.m.a η w) (graphAt w.val) :=
    .atom w trivial
  rw [hv.reads (he.advance X.h X.m.positive n),map_smul]
  refine hh.congr' ?_
  filter_upwards [move_related X w] with z hz
  rw [hv.reads (hz.advance X.h X.m.positive n),map_smul]

theorem coordinate_limit (w : Local X.F u) :
    Tendsto (fun z : Point 2 => X.m.Q (Shift.move z (atom X.m.a η w))) (𝓝 0)
      (𝓝 (X.m.Q (atom X.m.a η w))) := by
  refine query_limit X (fun z => ?_) (line X w)
  exact ((Shift.move z).le_of_opNorm_le (Shift.norm_le _) _).trans_eq (one_mul _)

theorem projected (w : Local X.F u) :
    Tendsto (fun z : Point 2 => X.m.π (Network.Mobius.Table.state K Δ
      (zoom Δ z 1 (graphAt w.val)))) (𝓝[≠] 0) (𝓝 (X.m.Q (atom X.m.a η w))) := by
  refine ((coordinate_limit X w).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [(move_related X w).filter_mono nhdsWithin_le_nhds,punctured X w] with z he hz
  exact (Acceleration.model X).evaluate he (.inside hz)

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
