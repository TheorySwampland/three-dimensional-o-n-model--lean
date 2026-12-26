module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Room.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.General

/-! The offset shell lies inside the unit slab at either endpoint.
Its distance to an older shell is controlled by the time coordinate
of the older shell, regardless of which endpoint was used there. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

open QFTInfra.Foundation
open Collision.Ring (Stack)
open Vertical (center inward ringAt shellAt)

variable {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {Δ r : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack}

theorem inward_norm (e : Bool) : ‖inward e‖ = 1 := by
  cases e <;> simp [inward, Pole.tip_norm]

theorem ring_near_at (e : Bool) (hr : 0 < r) {x : Point 2} (hx : x ∈ (shellAt e Γ r).region) :
    dist x (center e) ≤ 2*r := by
  rw [dist_comm]
  exact (Ring.shell_dist_at (inward_norm e) hr hx).2.trans (by linarith only [hr])

theorem Room.safe_ring_at (hc : Room A S r) (e : Bool) (Γ : Ring.Gauge) : Safe A r (shellAt e Γ r) where
  apart x hx y hy := by
    rw [dist_comm]
    exact le_trans (by linarith only [hc.width, hc.pos])
      (le_dist_of_near (ring_near_at e hc.pos hy) (A.time x hx))
  band x hx := by
    have ht : (center e + r • inward e) 0 = if e then 1-r else r := by
      cases e <;> simp [center, inward, Pole.tip_apply, sub_eq_add_neg]
    change dist x (center e + r • inward e) ≤ 2*(r/16) at hx
    have hs := (abs_time_sub_le_dist _ _).trans hx
    rw [ht, abs_le] at hs
    split at hs <;> constructor <;> linarith only [hs.1, hs.2, hc.width, hc.pos, A.small]
  away x hx y hy := by
    rw [dist_comm]
    exact le_trans (by linarith only [hc.width, hc.pos])
      (le_dist_of_near (ring_near_at e hc.pos hy) (A.time x hx))

theorem Room.ring_apart_at {Q : BudgetAt ν z Γ} (hc : Room A S r) (hs : FitsAt Q A S) (e : Bool)
    (j : Fin S.length) (x : Point 2) (hx : x ∈ (shellAt e Γ r).region)
    (y : Point 2) (hy : y ∈ (S.zone j).region) : S.radius j / 4 ≤ dist x y :=
  le_trans (by linarith only [hc.inner j, hc.pos])
    (le_dist_of_near (ring_near_at e hc.pos hx) ((hs.safe j).band y hy))

theorem ring_near (e : Bool) (hr : 0 < r) {x : Point 2} (hx : x ∈ (ringAt e Δ r).region) :
    dist x (center e) ≤ 2*r :=
  ring_near_at (Γ := Ring.homogeneous Δ) e hr hx

theorem Room.safe_ring (hc : Room A S r) (e : Bool) (Δ : ℝ) : Safe A r (ringAt e Δ r) :=
  hc.safe_ring_at e (Ring.homogeneous Δ)

theorem Room.ring_apart (hc : Room A S r) (hs : Fits Q A S) (e : Bool)
    (j : Fin S.length) (x : Point 2) (hx : x ∈ (ringAt e Δ r).region)
    (y : Point 2) (hy : y ∈ (S.zone j).region) : S.radius j / 4 ≤ dist x y :=
  hc.ring_apart_at hs.general e j x hx y hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution
