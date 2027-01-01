module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Charge.Gauge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the same constant for point and derivative under any
bounded positive source, retaining the signed aperture losses. -/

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

variable {g : Gauge F.ν B}

theorem Gradient.Input.fee_le {s : ℕ} {p t : ℝ} (h : Gradient.Input F P X s p t C K) :
    Gradient.fee P.A P.C p t C K ≤ Gradient.fee P.A P.C p t C K + P.A*K :=
  le_add_of_nonneg_right (mul_nonneg P.wall.pos.le h.rate.le)

theorem Fine.extend (h : Fine F g r) (hr : r ≤ d) (hd : 8*d ≤ 1) : Fine F g d :=
  ⟨h.time,h.smooth,h.large,h.space.trans hr,hd⟩

theorem Fine.open_point (h : Fine F g r) (hx : ‖x‖ ≤ F.ρ)
    (hf : PositiveSource f B) (z : Site) :
    Paid (F.region z r) (F.site f)
      (shift z (F.point x) - F.mask r z f (shift z (F.point x)))
      (g.cost * r^(3/2:ℝ)) := by
  have hs := h.sensor hx
  have he := hs.opened h.space h.small hf z
  rw [show (9/4:ℝ)-3/4 = 3/2 by norm_num] at he
  have hr := h.ready.positive.trans_le h.space
  exact he.mono (mul_le_mul_of_nonneg_right (hs.fee_le.trans g.value_le) (by positivity))

theorem Fine.open_derivative (h : Fine F g r) (hx : ‖x‖ ≤ F.ρ)
    (hf : PositiveSource f B) (z : Site) (i : Fin 3) :
    Paid (F.region z r) (F.site f)
      (shift z (derivative F x i) - F.mask r z f (shift z (derivative F x i)))
      (g.cost * r^(1/2:ℝ)) := by
  have hs := h.slope hx i
  have he := hs.opened h.space h.small hf z
  rw [show (9/4:ℝ)-7/4 = 1/2 by norm_num] at he
  have hr := h.ready.positive.trans_le h.space
  exact he.mono (mul_le_mul_of_nonneg_right (hs.fee_le.trans (g.slope_le i)) (by positivity))

theorem Fine.point (h : Fine F g r) (hx : ‖x‖ ≤ F.ρ)
    (hf : PositiveSource f B) (z : Site) :
    Paid (F.region z r) (F.site f)
      (shift z (F.point x))
      (g.cost * r^(-(3/4:ℝ))) := by
  have hs := h.sensor hx
  have he := hs.full h.space h.small hf z
  have hr := h.ready.positive.trans_le h.space
  exact he.mono (mul_le_mul_of_nonneg_right g.value_le (by positivity))

theorem Fine.derivative (h : Fine F g r) (hx : ‖x‖ ≤ F.ρ)
    (hf : PositiveSource f B) (z : Site) (i : Fin 3) :
    Paid (F.region z r) (F.site f)
      (shift z (derivative F x i))
      (g.cost * r^(-(7/4:ℝ))) := by
  have hs := h.slope hx i
  have he := hs.full h.space h.small hf z
  have hr := h.ready.positive.trans_le h.space
  exact he.mono (mul_le_mul_of_nonneg_right (g.slope_le i) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
