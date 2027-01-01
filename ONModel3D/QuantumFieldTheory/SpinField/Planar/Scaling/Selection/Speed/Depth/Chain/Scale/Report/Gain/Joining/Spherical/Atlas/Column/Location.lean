module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Instrument
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Expansion.Transport
import Mathlib.Tactic.Linarith

/-! Local changes of variables for the real packet. Each bump
is placed in its own box, then in the face and finally in the common chart. -/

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

theorem valid (r : Spacing) : Integral.Valid (probeBall r) (s.site m i r) (s.scaleAt m i r) := by
  have h := (Integral.affine (s.offset m i) (s.pitch m r).property (probeBall r)).chain
    (Integral.change_valid (s.normal_unit m i) north_norm) (fun _ hx => s.local_safe m i r hx)
  simpa only [Function.comp_def,one_smul,one_mul,Resolution.site,Resolution.localPoint,
    Resolution.scaleAt,quotient] using! h.chain (Integral.affine origin one_pos Set.univ)
      (fun _ _ => Set.mem_univ _)

namespace Packet

variable (c : Packet X t n)

def inside (j : Fin n) (x : Point 2) := (c.box.scale j).val • x + c.box.center j

theorem inside_maps (j : Fin n) :
    Set.MapsTo (c.inside j) (closedBall 0 t.q) (probeBall windowRadius) := by
  intro x hx
  have hq : t.q ≤ u := (lt_add_of_pos_right _ (mul_pos
    (zero_lt_one.trans_le t.layout.protect) t.layout.pos)).le.trans t.layout.room.le
  have hn := (mem_closedBall_zero_iff.mp hx).trans hq
  have hi := (c.box.scale j).property
  have h : ‖c.inside j x‖ ≤ u := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul_of_nonneg hi.le,add_comm]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hn hi.le) ‖c.box.center j‖).trans
      (c.box.inside j)
  change R (c.inside j x) ≤ 1
  linarith only [h,Current.Multiple.radius_le_norm (c.inside j x),t.layout.small]

def location (j : Fin n) := s.site m i windowRadius ∘ c.inside j

def ratio (j : Fin n) (x : Point 2) :=
  s.scaleAt m i windowRadius (c.inside j x) * (c.box.scale j).val

theorem supplies (j : Fin n) :
    Integral.Leg Δ (closedBall 0 t.q) (c.location s m i j) (c.ratio s m i j)
      (c.color j) t.bump (Recipe.send windowRadius s hc m i (c.probe j)) := by
  have hb : HasCompactSupport ⇑t.bump :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal t.unit_bump.support isClosed_closedBall)
  exact Integral.Leg.joint (c.probe j)
    (Integral.Leg.affine (r := c.box.scale j) (b := c.box.center j)
      measurableSet_closedBall hb t.unit_bump.support)
    (isCompact_closedBall _ _) (valid s m i windowRadius) (c.inside_maps j)
    (Recipe.sends windowRadius s hc m i)

end Packet
end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
