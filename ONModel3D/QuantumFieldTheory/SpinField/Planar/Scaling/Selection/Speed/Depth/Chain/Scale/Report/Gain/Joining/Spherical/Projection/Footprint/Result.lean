module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single microscopic injection works in all mesh layers
with the stipulated multiplier. No neighbourhood is selected
after fixing a particular depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open QFTInfra.Foundation (Point radius)
open Atlas (Space)
open MeasureTheory Set Metric
open scoped ENNReal

namespace Footprint

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open Registration
open Registration.Arm (Anchor)
open Mixed (Graph)

variable {κ : Type} {F F' : Frame κ} {u s K C ε : ℝ}
    {v : Space} {ρ a : Spacing} {M : Model F}

open Atlas.Column
open Calibration.High (Supply)
open Network.Eliminate (low)
open Mark (negative)
open Mark.Orbit (push)
open Stress.Insertion.Radial (UnitRadius)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {t : Atlas.Column.Kit X.F u Δ η}
    {c : Atlas.Column.Selected X t} {sp : Spectrum Q Δ}

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

local notation "U" => low Q Δ p
local notation "E" => Slot.Mass X.F u

open Atlas (Cell)

namespace SeedPair

variable (j : SeedPair M sp c s)

theorem uniform :
    ∀ᶠ δ in 𝓝 Δ, ∀ (K : ℝ) (g : Arm.Geometry M K) (he : K = 4*M.radius)
      (n : ℕ) (l : Patch.Mesh M K n) (i : Cell n),
      ‖j.picture g he l i δ‖ ≤ ‖j.sample Δ‖ + 1 ∧ ∀ x, j.Correct g he l i δ x := by
  filter_upwards [j.prepare,Footprint.uniform (M := M) (s := s) (a := j.a) (C := j.C) (ε := j.θ.val) j.sample j.analytic] with δ hδ hc K g he n l i
  refine ⟨hc (j.mount g he l) (Anchor.cell i),fun x => ?_⟩
  have hw := hδ.1 x
  let r := j.mount g he l
  exact ⟨r.supported (p := Cell.center) (i := i) hw (Anchor.cell i),
    r.reads hw (Anchor.cell i),r.coupled (Anchor.cell i) hw j.cost j.wide⟩

end SeedPair

theorem microscopic (M : Model F) (sp : Spectrum Q Δ) (c : Atlas.Column.Selected X t)
    (hF : F.period = X.F.period) (hr : F.ratio.val = X.F.ratio.val)
    (hw : 32^3*M.loss ≤ 1) (hσ : Letter.Period.Magnetic.Placement.loss X.F (32^3*M.loss) ≤ t.σ)
    (hk : 16 ≤ K) :
    Nonempty (SeedPair M sp c (128*K)⁻¹) := by
  have hp : 0 < K := by linarith
  apply select M c sp hF hr hw hσ (by positivity)
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

end Footprint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
