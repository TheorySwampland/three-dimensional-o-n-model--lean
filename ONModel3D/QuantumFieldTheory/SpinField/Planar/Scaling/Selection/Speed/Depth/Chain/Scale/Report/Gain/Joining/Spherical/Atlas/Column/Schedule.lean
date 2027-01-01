module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Magnetic.Width
import Mathlib.Tactic.Linarith

/-! Keep the supplied layout, graph weights and retained basis at
exactly the width of the scheduled layer. No second frame is selected. -/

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


open Letter.Period.Magnetic
open Equator.Rigid (normalizedLaw)

variable (sp : Flow.Spectrum Q Δ) {θ : Wide} (hθ : θ.val ≤ 1/10)
    {σ q : ℝ} (G : Initial.Layout X.F u q) (hσ : 0 < σ)
    (hs : Δ + 4*σ < 3/2) (hloss : Placement.loss X.F θ.val ≤ σ)

def layer : Kit X.F u Δ θ where
  q := q
  σ := σ
  layout := G
  pos := hσ
  dimension := sp.positive
  room := by linarith only [hs,hσ]
  loss := hloss

def select : Selected (X.atWidth θ hθ) (layer X sp G hσ hs hloss) :=
  (available _ _).some

def physical (s : Resolution) : Instrument s (Index Q Δ p) :=
  (select X sp hθ G hσ hs hloss).instrument s sp.system.normalized

theorem uniform (s : Resolution) (m : ℕ) :
    ((physical X sp hθ G hσ hs hloss s).grid m).B =
      (select X sp hθ G hσ hs hloss).ceiling := rfl

theorem projects (x : L) :
    (X.atWidth θ hθ).m.Q ((select X sp hθ G hσ hs hloss).injection Δ x) = x :=
  Selected.variation_project _ x

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
