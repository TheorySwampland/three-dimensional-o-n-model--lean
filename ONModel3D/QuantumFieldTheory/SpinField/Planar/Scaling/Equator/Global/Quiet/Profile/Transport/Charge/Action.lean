module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Charge.Replace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay all Taylor terms of a translated conformal velocity on a
common surrounding box. No estimate on the value of the unsmoothed
tensor is used. -/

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

variable {g : Gauge F.ν B} {Y : Observable} {a : Velocity} {A : Site → ℝ}

structure MotionBound (a : Velocity) (x y : Point 2) (ρ H : ℝ) : Prop where
  value : ∀ j, |a.value y j| ≤ H
  weight : |a.weight y| ≤ H
  turn : ∀ j, |a.turn y j| ≤ H
  bend : |a.bend| ≤ H
  value_change : ∀ j, |a.value (x+y) j - a.value y j| ≤ H*ρ
  weight_change : |a.weight (x+y) - a.weight y| ≤ H*ρ

def action (F : Frame) (a : Velocity) (b : ℝ) (x : Point 2) :=
  (∑ j, a.value x j • derivative F x j) + a.weight x • (b • F.point x)

def actionCost (g : Gauge ν B) (c : Costs ν) (L K H u ρ r d : ℝ) :=
  3*(H*ρ*(g.cost*d^(-(7/4:ℝ))) + H*(g.cost*r^(1/2:ℝ)+liftCost g.price*K)) +
    (H*ρ*(c.first L*(g.cost*d^(-(3/4:ℝ)))) +
      H*(c.first L*(g.cost*r^(3/2:ℝ)) + liftCost g.price*(c.first L*c.remainder u (d/64)))) +
    3*(H*(liftCost g.price*(c.first L*c.remainder u (d/64)))) +
    H*(liftCost g.price*(c.second L*c.B*u^(1/4:ℝ)))

theorem Contact.action (h : Contact F g c U u r d L K) (hf : PositiveSource f B)
    (z : Site) (hx : ‖x‖ ≤ F.ρ) (hb : MotionBound a x (F.position z) F.ρ H) :
    Paid (F.region z d) (F.site f)
      (action F a (F.count u) (x + F.position z) -
        markedMap F r z f (surface F u U (a.field F (F.position z)) * F.point x))
      (actionCost g c L K H u F.ρ r d) := by
  have ht := h.fine.extend h.reach.grows h.reach.small
  have hr (j : Fin 3) := paid_weight (ht.derivative hx hf z j) (h.replace_derivative hf z hx j)
    (hb.value j) (hb.value_change j)
  have h₁ := paid_three hr
  rw [Finset.sum_sub_distrib] at h₁
  have h₂ := paid_weight (paid_scale (ht.point hx hf z) h.laws.count.coefficient)
    (h.replace_count hf z hx) hb.weight hb.weight_change
  have h₃ := paid_three (fun j => paid_scale (h.replace_rotation hf z hx a.i j) (hb.turn j))
  have h₄ := paid_scale (h.reach.special hf z hx h.laws a.i) hb.bend
  have hh := (((h₁.add h₂).sub h₃).sub h₄)
  rw [h.laws.marked_surface,Transport.action]
  simp only [← Gradient.shifted h.fine.smooth,Frame.point_shift]
  rw [sub_add_eq_sub_sub,sub_add_eq_sub_sub,add_sub_add_comm]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
