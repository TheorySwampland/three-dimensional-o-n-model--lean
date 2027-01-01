module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Input

/-! The packet boxes remain disjoint after transport, including
the reflected side. Distinct cells cannot contribute colliding points. -/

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

variable (c : Packet X t n) {x y : Point 2}

theorem within {j : Fin n} (hx : ‖x‖ ≤ t.q) :
    dist (c.inside j x) (c.box.center j) < (c.box.scale j).val*u := by
  have hq : t.q < u := (lt_add_of_pos_right _ (mul_pos
    (zero_lt_one.trans_le t.layout.protect) t.layout.pos)).trans t.layout.room
  rw [dist_eq_norm,inside,add_sub_cancel_right,norm_smul_of_nonneg (c.box.scale j).property.le]
  exact mul_lt_mul_of_pos_left (hx.trans_lt hq) (c.box.scale j).property

theorem apart {j l : Fin n} (hx : ‖x‖ ≤ t.q) (hy : ‖y‖ ≤ t.q)
    (h : c.inside j x = c.inside l y) : j = l := by
  by_contra hn
  have hd := dist_triangle (c.box.center j) (c.inside j x) (c.box.center l)
  rw [dist_comm (c.box.center j) (c.inside j x)] at hd
  have hu := c.within (j := l) hy
  rw [← h] at hu
  have hv := hd.trans_lt (add_lt_add (c.within hx) hu)
  rw [dist_eq_norm] at hv
  exact hv.not_ge (c.box.apart _ _ hn)

theorem local_site {j : Fin n} (hx : ‖x‖ ≤ t.q) :
    (c.input s hc m i j).site x ∈ s.cap m i := by
  have hw := c.inside_maps j (mem_closedBall_zero_iff.mpr hx)
  by_cases h : i ∈ s.side m
  · simp only [input,h,ite_true]
    exact s.site_cap m i windowRadius hw
  simp only [input,h,ite_false]
  simpa only [s.square m i] using! cap_mirror s m (s.pair m i)
    (s.site_cap m (s.pair m i) windowRadius hw)

theorem identify {j l : Fin n} (hx : ‖x‖ ≤ t.q) (hy : ‖y‖ ≤ t.q)
    (h : (c.input s hc m i j).site x = (c.input s hc m i l).site y) : j = l := by
  have hw := c.inside_maps j (mem_closedBall_zero_iff.mpr hx)
  have hv := c.inside_maps l (mem_closedBall_zero_iff.mpr hy)
  apply c.apart hx hy
  by_cases hi : i ∈ s.side m
  · simp only [input,hi,ite_true] at h
    exact (valid s m i windowRadius).injective hw hv h
  simp only [input,hi,ite_false,Function.comp_apply] at h
  exact (valid s m (s.pair m i) windowRadius).injective hw hv
    ((Collision.Mirror.point_involutive (1/2)).injective h)

end Packet
end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
