module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Rotation.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The four kinds of contact with the radial mask. Here
translations have already been compared with derivatives
and the rotational coefficient vanishes by reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Selection.Speed (spacing)
open QFTInfra.LatticeMaximalCorrelation (shift)
open QFTInfra.Foundation (Point)
open Insertion (Frame Entries Rate Edge SensorWall)
open Rigid.Special.WallFilter
open Rigid.Special.WallFilter.Lattice (pair)
open Rigid.Special.Source.Flux (position_cubic clip_cubic sites_add)
open Mesh.Grid.Cube (sites direction_unit)
open Selection.Observation.Estimate.Single (spin gain)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
open Real (exp)

variable {F : Frame} {ν : State} {u P K H L α C : ℝ} {U : Raw}
    {i j : Fin 3} {X : Observable}
open Rigid.Special.Source.Flux (layer_price layer_support speed speed_bound)
open Rigid.Special.Source.Insertion (point_bounded)
open Thermal.Exclusion.Wall.Prediction (Pin pin)
open Real Set
variable {v D B N : ℝ} {x : Point 2} {r : ℕ} {Y : Observable}

def Costs.first (c : Costs ν) (P : ℝ) := slabCost c.rate.E c.C c.H 66 P
def Costs.second (c : Costs ν) (P : ℝ) := slabCost c.rate.E c.C c.H 5445 P

variable {c : Costs F.ν}

theorem Costs.first_pos (c : Costs ν) (hP : 0 < P) : 0 < c.first P :=
  slabCost_pos _ _ c.edge_pos (by norm_num) hP

theorem Costs.second_pos (c : Costs ν) (hP : 0 < P) : 0 < c.second P :=
  slabCost_pos _ _ c.edge_pos (by norm_num) hP

structure Laws (F : Frame) (u : ℝ) (U : Raw) (P : ℝ) (c : Costs F.ν) : Prop where
  place : Place F u c
  entries : Entries (exp F.t) u P (Count.corrected (spacing F.t) U F.A)
  positive : 0 < P
  vector_eq : F.V = vector (spacing F.t) U
  polar : Polar F.defect
  trace : ∀ σ, (U σ).trace = 0
  symmetric : ∀ σ, (U σ).IsSymm

theorem Laws.dilation (h : Laws F u U P c) :
    Slab F u c.rate.E.α (F.flux u) (c.first P) := by
  have hp := h.place
  let w := Count.dilation (exp F.t)
  have hd (j : Fin 3) (z : Site) (hz : ‖z‖ ≤ 33*(u*exp F.t)) :
      |w j z| ≤ 66*u := by
    have he : ‖F.position z‖ ≤ 33*u := by
      rw [Frame.position_norm,div_le_iff₀ (exp_pos _),mul_assoc]
      exact hz
    exact (show |F.position z j| ≤ ‖F.position z‖ by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (F.position z) j).trans
        (by linarith only [he,hp.aperture.1])
  have hs := surface_slab c.rate.E c.pin_pos c.pinned c.edge c.edge_pos hp.aperture.1
    hp.fine h.entries (by norm_num : 0 ≤ (66:ℝ)) hd
  unfold surface w at hs
  rw [Count.corrected_flux (F.clip_cut hp.aperture.1).support h.trace] at hs
  rw [Frame.flux,Frame.defect,h.vector_eq]
  exact hs

theorem Laws.angular (h : Laws F u U P c) (i j : Fin 3) :
    Slab F u c.rate.E.α (rotation F u i j) (c.first P) ∧
      Count.beta F.ν (rotation F u i j) = 0 := by
  have hp := h.place
  have hs := surface_slab c.rate.E c.pin_pos c.pinned c.edge c.edge_pos hp.aperture.1
    hp.fine h.entries (by norm_num : 0 ≤ (66:ℝ)) (angular_bound F hp.aperture.1 i j)
  rw [rotation_balance hp.aperture.1 h.vector_eq h.symmetric] at hs
  obtain ⟨_,ha⟩ := rotation_odd h.polar u i j
  exact ⟨hs,central_zero c.rate.E.test hs.localize.scalar ha⟩

theorem Laws.special (h : Laws F u U P c) (i : Fin 3) :
    Slab F u c.rate.E.α (surface F u U (speed F i)) (c.second P * u) := by
  have hp := h.place
  have hu := hp.aperture.1
  have hs := surface_slab c.rate.E c.pin_pos c.pinned c.edge c.edge_pos hu hp.fine h.entries
    (by positivity : 0 ≤ 5445*u) (fun j z hz => speed_bound F hu hz i j)
  rw [show slabCost c.rate.E c.C c.H (5445*u) P = c.second P * u by
    unfold Costs.second slabCost; ring] at hs
  exact hs

theorem Laws.special_price (h : Laws F u U P c) (hx : ‖x‖ ≤ F.ρ)
    (hr : 4096 * core F u ≤ r) (i : Fin 3) :
    prediction (surface F u U (speed F i) * F.point x) r ≤
      c.second P * c.B * u^(1/4:ℝ) := by
  obtain ⟨ho,_,hd⟩ := h.place.gap hx
  have hu := h.place.aperture.1
  have hl := h.special i
  refine (hl.product hr (point_bounded h.place.smooth _) (Frame.point_support h.place.smooth ho)).trans
    ((mul_le_mul_of_nonneg_left hd hl.localize.nonneg).trans_eq ?_)
  rw [show c.second P * u * (c.B * u ^ (-(3/4:ℝ))) =
      c.second P * c.B * (u ^ (1:ℝ) * u ^ (-(3/4:ℝ))) by rw [Real.rpow_one]; ring,
    ← Real.rpow_add hu]
  norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
