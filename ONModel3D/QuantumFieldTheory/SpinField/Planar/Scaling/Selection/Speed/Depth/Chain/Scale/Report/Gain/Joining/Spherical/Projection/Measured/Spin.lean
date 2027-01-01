module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Measured.Input

/-! The radial conversion and the microscopic packet preserve
the same involution. The odd field has zero vacuum coefficient
before centering. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Calibration.High (Supply)
open Network.Eliminate (low)
open Network.Flow.Slot (Mass dimension)
open QFTInfra.Foundation (Point)
open Tower
open Channel
open Coordinate

namespace Measured

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u θ : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)
    (s : Spectrum Q Δ) (hp : 0 ≤ p)

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
variable {G V W : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : Projection.Section (Mass X.F u) V)
    (o : Projection.Section (Mass X.F u) W)
    {n m : ℕ} {c R K C : ℝ} {v : Table.Map X.F.Tone}

open Footprint
open Registration

variable {F : Frame κ} {M : Model F} {μ₀ : ℝ}
    {t : Atlas.Column.Kit X.F u Δ η} {f : Atlas.Column.Selected X t}
    (j : SeedPair M s f μ₀)

local notation "Z" => Table.Map X.F.Tone

open Mark (negative)
open Mark.Orbit (push)

variable (h : Coordinate.Even X)

def Proper (v : Z) := ∀ x, push negative (input X s j v x) =
    input X s j v (Coordinate.spin s p x)

theorem proper (hs : ∀ x : E, X.m.Q (push negative x) = Coordinate.spin s p (X.m.Q x)) :
    ∀ᶠ v in 𝓝 X.base, Proper X s j v := by
  have ht := X.gauge.dimension_analytic.continuousAt.tendsto
  rw [X.gauge.height] at ht
  exact ht.eventually (j.ordinary_spin hs)

theorem signed (hv : Proper X s j v) (ε : ℝ) (he : ε^2 = 1)
    (y : (Coordinate.radial s hp).space ε) :
    (graph X s h).part ε (input X s j v y.val) = input X s j v y.val := by
  refine (graph X s h).whole_fixed ε he ?_
  have hy := (Coordinate.radial s hp).sign ε he y.val
  rw [((Coordinate.radial s hp).mem _ _).mp y.property] at hy
  change Coordinate.spin s p y.val = ε • y.val at hy
  change push negative (input X s j v _) = ε • input X s j v _
  rw [hv,hy,map_smul]

theorem readable (hv : Proper X s j v) (y : evenSpace s hp) :
    (full X s h).push ((positive X s hp (Channel.center X s h) (full X s h) j).j v y) =
      input X s j v y.val :=
  signed X s hp j h hv 1 (by norm_num) y

theorem magnetic_read (hv : Proper X s j v) (y : First.first s hp) :
    (minus X s h).push ((magnetic X s hp (minus X s h) j).j v y) =
      input X s j v y.val.val := by
  let x := input X s j v y.val.val
  have hm := signed X s hp j h hv (-1) (by norm_num) y.val
  have hx : x ∈ (graph X s h).whole (-1) := ((graph X s h).mem_whole _ _).mpr hm
  have hz := (graph X s h).odd_zero ⟨x,hx⟩
  change (graph X s h).part (-1) ((graph X s h).center x) = x
  change (graph X s h).value x = 0 at hz
  rw [Signed.Data.center_apply,hz,zero_smul,sub_zero]
  exact hm

end Measured

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
