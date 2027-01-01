module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Deck
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Expansion.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Fiber

/-! Place arbitrary collision-free configurations in the boxes
of a single packet. The exact graph price is carried by Slot.point. -/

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

open Mark (Leg token)
open Expansion

namespace Packet
variable (c : Packet X t n) (k : Fin n → ℕ) (x : Tuple k)

def diagram :=
  c.box.assemble (fun j => t.layout.diagram (fun _ => c.color j) (x j))

theorem diagram_plain (hx : ∀ j, Good t.q (x j)) :
    Plain (c.diagram k x).val := by
  apply Initial.Window.stack_plain
  intro j
  rw [Letter.Period.Magnetic.Placement.Layout.families,t.layout.diagram_val _ (hx j)]
  exact fun _ => rfl

theorem deck_diagram (hx : ∀ j, Good t.q (x j))
    (hp : ∀ j l, 0 < (c.input s hc m i j).scale (x j l)) :
    Mark.affine ℝ (origin,windowRadius) (s.deck m i (c.diagram k x).val) =
      ∏ j, ∏ l, token ℝ (Expansion.magnetic t (c.input s hc m i) k x j l (hp j l)) := by
  rw [diagram,Letter.Period.Magnetic.Placement.Layout.assemble,s.deck_stack,map_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [Letter.Period.Magnetic.Placement.Layout.families,t.layout.diagram_val _ (hx j),s.deck_shift]
  change (∏ l : Fin (k j), token ℝ (s.shifted m i
    (c.boxLeg j (x j l) (t.layout.unitAt (x j) l)))) = _
  refine prod_congr rfl fun l _ => congrArg _ (Prod.ext ?_ (Prod.ext (Subtype.ext ?_) rfl))
  · exact c.shifted_center s hc m i j _ _
  exact c.shifted_unit s hc m i j _ _

end Packet
end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
