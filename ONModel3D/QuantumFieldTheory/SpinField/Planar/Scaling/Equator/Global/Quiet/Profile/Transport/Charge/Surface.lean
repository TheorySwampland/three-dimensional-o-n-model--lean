module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Charge.Decay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The price of a marked surface residual under the full background
source, uniformly in the enclosing volume and the lattice center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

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

def liftCost {B : ℝ} (P : Pricing ν B) := P.A + transferCost P.A P.C 1

theorem liftCost_pos (P : Pricing ν B) : 0 < liftCost P :=
  add_pos P.wall.pos (transferCost_pos P.wall.pos P.field.positive (by norm_num))

structure Reach (F : Frame) {B : ℝ} (P : Pricing F.ν B) (c : Costs F.ν)
    (u r d : ℝ) : Prop where
  place : Place F u c
  ready : F.Ready P r
  space : c.needed*u ≤ r
  grows : r ≤ d
  small : 8*d ≤ 1

theorem Reach.pay (h : Reach F P c u r d) (hf : PositiveSource f B) (z : Site)
    (hl : localized F u X) (hK : 0 ≤ K)
    (he : ∀ v ∈ Icc r d, prediction X (Count.inner (exp F.t) v) ≤ K*(d/v)) :
    Paid (F.region z d) (F.site f) (F.mask r z f (shift z X)) (liftCost P * K) := by
  refine h.ready.paid_transfer h.grows h.small hf hl.1
    (dependsOn_box_mono (h.place.radius h.space) hl.2) z (p := 1)
    (by constructor <;> norm_num) hK (fun v hv => ?_)
  rw [rpow_one]
  exact he _ hv

theorem Reach.pay_const (h : Reach F P c u r d) (hf : PositiveSource f B) (z : Site)
    (hl : localized F u X) (hK : 0 ≤ K)
    (he : ∀ n, 4096*core F u ≤ n → prediction X n ≤ K) :
    Paid (F.region z d) (F.site f) (F.mask r z f (shift z X)) (liftCost P * K) := by
  refine h.pay hf z hl hK fun v hv => (he _ (h.place.radius (h.space.trans hv.1))).trans ?_
  exact le_mul_of_one_le_right hK ((one_le_div (h.ready.positive.trans_le hv.1)).mpr hv.2)

theorem Reach.affine (h : Reach F P c u r d) (hf : PositiveSource f B) (z : Site)
    (hx : ‖x‖ ≤ F.ρ) (ha : Affine F u c L b X) :
    Paid (F.region z d) (F.site f) (F.mask r z f (shift z (X * F.point x - b • F.point x)))
      (liftCost P * (L * c.remainder u (d/64))) := by
  have hd := h.ready.positive.trans_le h.grows
  have hL := (abs_nonneg b).trans ha.coefficient
  have hu := h.place.aperture.1
  refine h.pay hf z (ha.localize x hx)
    (mul_nonneg hL (c.remainder_pos hu (by positivity)).le) ?_
  intro v hv
  have hv' := h.ready.positive.trans_le hv.1
  have hi : v/64 ∈ Ioc (0:ℝ) 1 := ⟨by positivity,by linarith only [hv.2,h.small]⟩
  refine (ha.outer _ hi (c.needed_le hu (h.space.trans hv.1)).1 x hx).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (c.remainder_shift hu hv' hv.2) hL

theorem Reach.special (h : Reach F P c u r d) (hf : PositiveSource f B) (z : Site)
    (hx : ‖x‖ ≤ F.ρ) (ha : Laws F u U L c) (i : Fin 3) :
    Paid (F.region z d) (F.site f)
      (F.mask r z f (shift z (surface F u U (speed F i) * F.point x)))
      (liftCost P * (c.second L * c.B * u^(1/4:ℝ))) := by
  have hu := h.place.aperture.1
  have ha' := c.second_pos ha.positive
  have hb := c.sensor.positive
  exact h.pay_const hf z (ha.special_local hx i) (by positivity)
    (fun _ hn => ha.special_price hx hn i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
