module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mask.Layer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The total lattice weight of a commutator on the annulus is
proportional to its physical quadratic scale. -/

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

def layerCost (g : Gauge ν B) (K L H u r : ℝ) :=
  Count.volumeCost * u^3 * (K*(H/u)) * openingPrice g L (u/128) r

theorem openingPrice_nonneg (g : Gauge ν B) (hL : 0 ≤ L) (hb : 0 < b) (hr : 0 < r) :
    0 ≤ openingPrice g L b r := by
  have ha := g.price.wall.pos
  have hC := g.price.field.positive
  have hk := g.price.spin.positive
  have hg := g.positive
  unfold openingPrice expense
  positivity

theorem opened_price (hu : 0 < u) (hr : 36*u ≤ r) (hfine : 128 ≤ u*exp F.t)
    (hb : Fine F g (u/128)) (hd : 8*r ≤ 1)
    (hf : PositiveSource f B) (hx : ‖x‖ ≤ F.ρ) (hT : Insertion.Entries (exp F.t) (u/128) L T)
    (he : Edge K) (hK : 0 < K) (hH : 0 ≤ H)
    {v : Site → ℝ} (hv : ∀ w, ‖w‖ ≤ 33*(u*exp F.t) → |v w| ≤ H)
    (i j : Fin 3) (z : Site) :
    let k := Count.commutator (spacing F.t) i (F.clip u) v
    Paid (F.region z r) (F.site f)
      (openedLayer F u z f x (T i j) k -
        markedMap F r z f (Count.layer (core F u) k (T i j) * F.point x))
      (layerCost g K L H u r) := by
  intro k
  have hw : ∀ w, ‖w‖ ≤ 33*(u*exp F.t) → |v w| ≤ H/u*u := by
    rw [div_mul_cancel₀ _ hu.ne']
    exact hv
  have hL := (mul_nonneg (by positivity) (prediction_nonneg ..)).trans (hT.price i j)
  have hp := openingPrice_nonneg g hL (by positivity : 0 < u/128)
    (by linarith only [hu,hr] : 0 < r)
  rw [central_layer,openedLayer,← Finset.sum_sub_distrib]
  have hh (w) (hw' : w ∈ Count.annulus (core F u)) :=
    paid_scale ((annulus_room hu hr hfine hw' z).tensor hb hd hf hx hT i j)
      (F.surface_bound he hK hu hfine i hw hw')
  simp only [← smul_sub]
  refine (sum_paid _ hh).mono ?_
  unfold layerCost
  have he' := mul_le_mul_of_nonneg_right (Count.annulus_volume (exp_pos F.t) hfine)
    (mul_nonneg (show 0 ≤ K*(H/u) by positivity) hp)
  unfold core
  exact le_trans (le_of_eq (by ring)) (he'.trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Mask
end
