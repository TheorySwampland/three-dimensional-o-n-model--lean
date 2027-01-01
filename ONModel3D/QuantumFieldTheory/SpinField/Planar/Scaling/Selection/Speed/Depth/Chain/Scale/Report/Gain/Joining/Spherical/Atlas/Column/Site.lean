module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Flip

/-! The two descriptions of a physical leg agree, including both
the pitch of its face and the varying conformal unit of its center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Mark (Leg token)
open Finset
open scoped Classical

namespace Resolution
variable (s : Resolution) (m : ℕ) (i : Fin (s.count m))

open Column (windowRadius)

def pinned (x : Point 2) (r : Spacing) (a : Fin 2) : Leg :=
  (s.localAt m i x,s.pitch m windowRadius * r,a)

def shifted (x : Leg) :=
  Mark.placeLeg (origin,windowRadius) (Mixed.leg (s.normal m i) north (s.pinned m i x.1 x.2.1 x.2.2))

theorem axis (x : Leg) :
    (s.shifted m i x).1 = change (s.normal m i) north (s.localAt m i x.1) + origin := by
  change origin + (1:ℝ) • change (s.normal m i) north (s.localAt m i x.1) = _
  rw [one_smul,add_comm]

theorem step (x : Leg) : (s.shifted m i x).2.1.val =
    quotient (s.normal m i) (s.localAt m i x.1) * (s.pitch m windowRadius).val *
      x.2.1.val := by
  change (1:ℝ) * (quotient (s.normal m i) (s.localAt m i x.1) *
    ((s.pitch m windowRadius).val * x.2.1.val)) = _
  rw [one_mul,mul_assoc]

theorem step_mirror (x : Point 2) (h : i ∉ s.side m) :
    quotient (s.normal m i) (s.localAt m i x) =
      quotient (s.normal m (s.pair m i)) (s.localPoint m (s.pair m i) windowRadius x) := by
  rw [quotient,s.change_at m i x h,s.local_mirror m i x h,unit_mirror,unit_mirror]
  rfl

end Resolution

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

def boxLeg (j : Fin n) (x : Point 2) (r : Spacing) : Leg :=
  (c.inside j x,c.box.scale j * r,c.color j)

theorem shifted_center (j : Fin n) (x : Point 2) (r : Spacing) :
    (s.shifted m i (c.boxLeg j x r)).1 = (c.input s hc m i j).site x := by
  rw [s.axis]
  by_cases h : i ∈ s.side m
  · simp only [input,h,ite_true,Resolution.localAt,Resolution.oriented]
    rfl
  rw [s.change_at m i _ h]
  simp only [input,h,ite_false,Function.comp_apply,location,Resolution.site,Resolution.mirror_origin]
  rfl

theorem shifted_unit (j : Fin n) (x : Point 2) (r : Spacing) :
    (s.shifted m i (c.boxLeg j x r)).2.1.val = (c.input s hc m i j).scale x * r.val := by
  rw [s.step]
  change _ * ((c.box.scale j).val * r.val) = _
  rw [← mul_assoc _ _ r.val]
  by_cases h : i ∈ s.side m
  · simp only [input,h,ite_true,Resolution.localAt,Resolution.oriented]
    rfl
  rw [s.step_mirror m i _ h]
  simp only [input,h,ite_false]
  rfl

end Packet
end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
