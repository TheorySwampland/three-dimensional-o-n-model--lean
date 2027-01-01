module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Tracks
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Sector.Change
import Mathlib.Tactic.Positivity

/-! Package both bands of the physical edge in the coordinates of
the ordinary supply. The auxiliary part is allowed to depend on
the actual child, its parent and their positions. -/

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

def edgeCost (M : Model F) (K H C : ℝ) (t : Spacing) :=
  max 1 (max (highPrice X M K H C t) (lowPrice X M K C t))

variable (h : Link M K (X.m.a*X.F.ratio.val^3) t n b m)
    (a : Outlet M K (X.m.a*X.F.ratio.val^3) H t (n*b)) (q : Outlet M K (X.m.a*X.F.ratio.val^3) H t n)
    (x : Cell (n*b)) (z : Point 2) {v : Table.Map X.F.Tone}

theorem tracks (hr : F.ratio.val = X.F.ratio.val)
    (hf : Stream.Fees X v C) (hw : Stream.Window X v (m+1))
    (hδ : 0 ≤ δ) (hd : δ ≤ 2) :
    Carrier.Tracks X.m.Q X.m.S (Acceleration.motion X.m (m+1)) (Band.deliver X (m+1) v z)
      (edge X h a q x z v δ) (edgeCost X M K H C t) ((X.F.ratio.val^(m+1))^(-d)) := by
  have hB : 0 < X.F.ratio.val := X.F.ratio.property
  refine ⟨zero_le_one.trans (le_max_left ..),?_,?_,?_⟩
  · intro y
    rw [edge_pure]
    rfl
  · intro y hy
    have he := high X h a q x z hr hf hw hδ hd y hy
    rw [h.steps,hr] at he
    exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left ..).trans (le_max_right ..)) (by positivity)) (norm_nonneg _))
  intro y
  exact (low_bound X h a q x z hf hw hδ hd y).trans
    (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (norm_nonneg _))

end Patch


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
