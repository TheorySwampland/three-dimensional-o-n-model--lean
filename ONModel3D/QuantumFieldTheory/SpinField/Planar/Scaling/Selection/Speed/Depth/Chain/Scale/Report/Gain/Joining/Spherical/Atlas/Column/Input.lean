module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Location

/-! Read the opposite hemisphere by applying the very same probe
to the reflected field. No extra sign or Jacobian is introduced. -/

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

variable {X t}

open Metric

variable {μ : FieldLaw 2} (s : Resolution) (hc : ConformalLaw μ Δ)
    (m : ℕ) (i : Fin (s.count m))

namespace Packet

variable (c : Packet X t n)

def input (j : Fin n) : Expansion.Input Δ where
  D := closedBall 0 t.q
  site := if i ∈ s.side m then c.location s m i j else
    Collision.Mirror.point (1/2) ∘ c.location s m (s.pair m i) j
  scale := if i ∈ s.side m then c.ratio s m i j else c.ratio s m (s.pair m i) j
  color := c.color j
  test := t.bump
  physical := if i ∈ s.side m then Recipe.send windowRadius s hc m i (c.probe j)
    else mirrorTest (Recipe.send windowRadius s hc m (s.pair m i) (c.probe j))
  leg := by
    split_ifs
    · exact c.supplies s hc m i j
    exact (c.supplies s hc m (s.pair m i) j).reflect
  frequency := (c.frequency j).val.val
  pos := (c.frequency j).property

end Packet

namespace Selected

variable (c : Selected X t)

theorem evaluate_input (a : Index Q Δ p) (ω : Field 2) :
    ((c.instrument s hc).grid m).read i a ω = (c.probes a).2.factor *
      ∏ j, sine ((c.probes a).2.input s hc m i j).frequency
        (ω ((c.probes a).2.input s hc m i j).physical) := by
  change (c.side s hc).symm m i a ω = _
  by_cases h : i ∈ s.side m <;> simp only [Side.symm,side,Packet.input,Packet.read,h,
    ite_true,ite_false,Function.comp_apply,mirror_apply]

end Selected
end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
