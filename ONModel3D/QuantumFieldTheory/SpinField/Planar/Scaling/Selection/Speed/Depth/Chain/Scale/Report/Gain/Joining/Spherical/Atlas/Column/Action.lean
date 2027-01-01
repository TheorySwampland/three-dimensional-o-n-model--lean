module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Derivative

/-! Coordinate signs for an equivariant reading of the retained space.
The signs commute with the whole analytic family of injections. -/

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

variable (c : Selected X t) (spin : low Q Δ p →L[ℝ] low Q Δ p)
    (h : ∀ w : Mass X.F u, X.m.Q (push negative w) = spin (X.m.Q w))

theorem injection_basis (z : ℝ) (j : Index Q Δ p) :
    c.injection z (c.b j) = (c.probes j).2.mass z := by
  rw [injection_apply]
  simp [Finsupp.single_apply]

include h

theorem spin_basis (j : Index Q Δ p) : spin (c.b j) = c.sign j • c.b j := by
  have hΔ : |Δ-Δ| ≤ t.σ := by simpa using t.pos.le
  rw [← c.reads j,← h,(c.probes j).2.mass_neg hΔ,map_smul]
  rfl

theorem parity (x : L) (j : Index Q Δ p) :
    c.coefficient j (spin x) = c.sign j * c.coefficient j x := by
  change c.b.repr (spin x) j = c.sign j * c.b.repr x j
  conv_lhs => rw [← c.b.sum_repr x,map_sum,map_sum,Finset.sum_apply']
  simp [c.spin_basis spin h,Finsupp.single_apply,mul_comm]

theorem intertwines {z : ℝ} (hz : |z-Δ| ≤ t.σ) (x : L) :
    push negative (c.injection z x) = c.injection z (spin x) := by
  rw [← c.b.sum_repr x,map_sum,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,map_smul,map_smul,c.injection_basis,
    (c.probes i).2.mass_neg hz,c.spin_basis spin h,map_smul,c.injection_basis]
  rfl

end Selected
end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
