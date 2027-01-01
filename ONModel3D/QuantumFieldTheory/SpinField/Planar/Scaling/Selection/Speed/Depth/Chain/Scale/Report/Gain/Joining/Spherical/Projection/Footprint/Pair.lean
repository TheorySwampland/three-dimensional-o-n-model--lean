module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Cell

/-! The first coordinate is an ordinary slot with normalized
low reading. Its spherical companion is supported at the same
cell and has a uniform operator bound. -/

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

namespace SeedPair

variable (j : SeedPair M sp c s)

def ordinary (δ : ℝ) : U →L[ℝ] E :=
  (Micro.reweight j.cost j.wide).comp (j.sample δ)

theorem ordinary_base (x : U) : X.m.Q (j.ordinary Δ x) = x := j.project x

private theorem post {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (J : B →L[ℝ] B)
    {y : ℝ → A →L[ℝ] B} (h : AnalyticAt ℝ y Δ) :
    AnalyticAt ℝ (fun δ => J.comp (y δ)) Δ :=
  ((ContinuousLinearMap.compL ℝ A B B J).analyticAt _).comp h

theorem ordinary_analytic : AnalyticAt ℝ j.ordinary Δ :=
  post (Micro.reweight j.cost j.wide) j.analytic

theorem ordinary_spin (h : ∀ w : E, X.m.Q (push negative w) = Coordinate.spin sp p (X.m.Q w)) :
    ∀ᶠ δ in 𝓝 Δ, ∀ x, push negative (j.ordinary δ x) = j.ordinary δ (Coordinate.spin sp p x) := by
  filter_upwards [j.prepare] with δ he x
  rw [ordinary,ContinuousLinearMap.comp_apply,Micro.reweight_negative,he.2 h,
    ContinuousLinearMap.comp_apply]

open Atlas (Cell)

variable {n : ℕ} (g : Arm.Geometry M K) (he : K = 4*M.radius)
    (l : Patch.Mesh M K n) (i : Cell n)

include he in
theorem mount : Mount M X.F u s j.a j.C j.θ.val (1/(n:ℝ)) (l.pitch g) :=
  site j.narrow j.fee g he X.h.upper l

def picture := (j.mount g he l).packet j.sample (Anchor.cell i)

theorem picture_analytic : AnalyticAt ℝ (j.picture g he l i) Δ :=
  Mount.analytic _ _ _ j.analytic

theorem picture_cost (δ : ℝ) : ‖j.picture g he l i δ‖ ≤ ‖j.sample δ‖ :=
  Mount.packet_bound ..

def Correct (δ : ℝ) (x : U) : Prop :=
  let z := Anchor.cell i
  let l₀ := 1/(n:ℝ)
  let r := l.pitch g
  let y := j.picture g he l i δ x
  M.forget Cell.center l₀ {i} (M.restrict Cell.center l₀ {i} y) = y ∧
    Reads M z r η s j.a l₀ δ (c.injection δ ((Micro.action sp p j.scale).symm x)) y ∧
    Coupled M z r η j.narrow.protect j.scale.2 j.a j.narrow.small j.narrow.tuned l₀
      (j.ordinary δ x) y

end SeedPair

end Footprint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
