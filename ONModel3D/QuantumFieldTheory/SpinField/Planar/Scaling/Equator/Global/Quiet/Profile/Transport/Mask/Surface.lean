module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mask.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The moving hole identity at one physical insertion. The outer
mask now follows the individual tensor sites. The original point
and its derivative stay at their true off-grid location. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Mask

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Selection.Speed (spacing)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open Insertion (Frame kernel kernel_smooth kernel_compact kernel_zero PositiveSource Pricing expense)
open scoped Topology ContDiff

variable {F : Frame} {ρ B C K : ℝ} {x y : Point 2} {i : Fin 3}
    {z : Site} {D : Finset Site}
open Selection.Observation.Estimate.Single (spin)
open Insertion (Rate rate)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
variable {ν : State} {u M : ℝ} {n : ℕ} {f : Point 2 → ℝ}

open Price (Paid)
open Frame (transferCost transferCost_pos)
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Rigid.Special.Source.Flux (speed)
open Rigid.Special.Source.Insertion (point_bounded)

variable {P : Pricing F.ν B} {d r v L H b : ℝ} {U : Raw} {X : Observable}
    {c : Costs F.ν} {j : Fin 3}

variable {Y : Observable} {A : Site → ℝ}
open Price (Hole Packing Charged)
open Insertion (cut cut_one cut_zero CompactSource)
variable {p q : Hole} {w : Site} {I J : Finset Site}
variable {g : Gauge F.ν B} {T : Count.Table}
variable {a : Velocity}
open Insertion (Edge)
open QFTInfra.LatticeMaximalCorrelation (shift_shift)

def moved (F : Frame) (U : Raw) (a : Velocity) (u : ℝ) (z : Site) (f : Point 2 → ℝ)
    (x : Point 2) :=
  ∑ j, ∑ i, openedLayer F u z f x (Count.corrected (spacing F.t) U F.A i j)
    (Count.commutator (spacing F.t) i (F.clip u) (a.field F (F.position z) j))

theorem moved_price (hu : 0 < u) (hr : 36*u ≤ r) (hfine : 128 ≤ u*exp F.t)
    (hb : Fine F g (u/128)) (hd : 8*r ≤ 1)
    (hf : PositiveSource f B) (hx : ‖x‖ ≤ F.ρ)
    (ht : Insertion.Entries (exp F.t) (u/128) L (Count.corrected (spacing F.t) U F.A))
    (he : Edge K) (hK : 0 < K) (hH : 0 ≤ H)
    (hv : ∀ j w, ‖w‖ ≤ 33*(u*exp F.t) → |a.field F (F.position z) j w| ≤ H) :
    Paid (F.region z r) (F.site f)
      (moved F U a u z f x -
        markedMap F r z f (surface F u U (a.field F (F.position z)) * F.point x))
      (3*(3*layerCost g K L H u r)) := by
  have hh := paid_three (fun j => paid_three (fun i =>
    opened_price hu hr hfine hb hd hf hx ht he hK hH (hv j) i j z))
  simp only [Finset.sum_sub_distrib] at hh
  simp only [moved,surface,Count.traction,F.surface_pair hu hfine,
    Finset.sum_mul,map_sum]
  exact hh

theorem action_move (h : Contact F g c U u r d L K) (hb : Fine F g (u/128))
    (hf : PositiveSource f B) (hx : ‖x‖ ≤ F.ρ)
    (ht : Insertion.Entries (exp F.t) (u/128) M (Count.corrected (spacing F.t) U F.A))
    (ha : MotionBound a x (F.position z) F.ρ H)
    (hv : ∀ j w, ‖w‖ ≤ 33*(u*exp F.t) → |a.field F (F.position z) j w| ≤ H) :
    Paid (F.region z d) (F.site f)
      (action F a (F.count u) (x + F.position z) - moved F U a u z f x)
      (actionCost g c L K H u F.ρ r d + 3*(3*layerCost g c.H M H u r)) := by
  have hu := h.reach.place.aperture.1
  have hs : 36*u ≤ r := by
    have hc := h.reach.space
    have hn : (16:ℝ) ≤ c.rate.E.c := by exact_mod_cast c.rate.E.size
    unfold Costs.needed at hc
    linarith only [hc,hu,mul_le_mul_of_nonneg_right hn hu.le]
  have hp := moved_price hu hs h.reach.place.fine hb h.reach.ready.small hf hx ht c.edge
    c.edge_pos ((abs_nonneg _).trans ha.bend) hv
  exact (h.action hf z hx ha).trans (hp.symm.extend (F.region_mono z h.reach.grows))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Mask
end
