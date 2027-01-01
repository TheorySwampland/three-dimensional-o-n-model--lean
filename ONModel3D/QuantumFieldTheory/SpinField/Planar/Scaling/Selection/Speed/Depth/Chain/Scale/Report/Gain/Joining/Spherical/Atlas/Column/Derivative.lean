module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Tag
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Differentiate the actual microscopic injection at zero input.
The varying dimension contributes nothing to this first variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Letter.Period.Magnetic
open Filter MeasureTheory
open scoped Topology Classical

namespace Column

variable {Ω Λ E G : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Network.Flow Network.Flow.Slot Calibration.High Acceleration
open Network.Eliminate (low)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] (X : Supply κ Q Δ p d u η)

local notation "W" => Mass X.F u
local notation "V" => (κ → ℝ)
local notation "L" => low Q Δ p

open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Mobius (Inner)
open Mobius.Table (Clean Converges state monic)
open Equator.Rigid (normalizedKernel)
open Stress.Geometry (continuous_radius)

variable {n : ℕ}

local notation "K" => normalizedKernel Q
local notation "R" => QFTInfra.Foundation.radius

open Letter.Period.Magnetic.Initial
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Points)
open Finset

variable (t : Kit X.F u Δ η)

open Reference.Observation (sine sine_bound)
open Letter.Packet.Field.Plane (mirrorField mirror_apply mirrorTest)
open Planar.Recovery.Strong.Magnetic (info evaluate)
open Stress (ConformalLaw)

variable {X t} {s : Resolution}


open Mark (negative)
open Mark.Orbit (push)

namespace Selected

variable (c : Selected X t)

def coefficient (i : Index Q Δ p) : L →L[ℝ] ℝ :=
  (c.b.coord i).toContinuousLinearMap

def injection (z : ℝ) : L →L[ℝ] W :=
  ∑ i, (c.coefficient i).smulRight ((c.probes i).2.mass z)

theorem injection_apply (z : ℝ) (x : L) :
    c.injection z x = ∑ i, c.b.repr x i • (c.probes i).2.mass z := by
  rw [injection,_root_.sum_apply]
  rfl

theorem at_base : c.injection Δ = c.lift := by
  apply ContinuousLinearMap.ext
  intro x
  rw [injection_apply]
  conv_rhs => rw [← c.b.sum_repr x,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,c.single]

private theorem analytic_right {B C : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (b : B →L[ℝ] ℝ)
    {g : ℝ → C} (hg : AnalyticAt ℝ g Δ) :
    AnalyticAt ℝ (fun z => b.smulRight (g z)) Δ :=
  ((StrongDual.smulRightL ℝ B C b).analyticAt _).comp hg

theorem analytic : AnalyticAt ℝ c.injection Δ := by
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact analytic_right (c.coefficient i) (c.probes i).2.analytic

theorem variation :
    HasFDerivAt (fun y : ℝ × L => c.injection y.1 y.2)
      (c.lift.comp (ContinuousLinearMap.snd ℝ ℝ L)) (Δ,0) := by
  have h := (c.analytic.differentiableAt.hasFDerivAt.comp (f := Prod.fst) (Δ,(0:L))
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (Δ,(0:L)))))
  simpa only [Function.comp_def,c.at_base,map_zero,add_zero] using
    h.clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (p := (Δ,(0:L))))

theorem variation_project (x : L) : X.m.Q (c.injection Δ x) = x := by
  rw [c.at_base,c.project]

end Selected
end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
