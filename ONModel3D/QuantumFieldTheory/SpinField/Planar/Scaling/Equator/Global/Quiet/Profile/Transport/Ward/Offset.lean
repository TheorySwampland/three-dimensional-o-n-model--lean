module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Ward.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Charge.Action
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The displacement between a continuous sensor and its lattice
center is paid at the contact radius, using the same bare spin
in both readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {g : Gauge F.ν B} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

def pointFee (g : Gauge ν B) := g.cost + 2*g.price.A*g.price.K

theorem pointFee_pos (g : Gauge ν B) : 0 < pointFee g := by
  have ha := g.price.wall.pos
  have hk := g.price.spin.positive
  exact add_pos g.positive (by positivity)

theorem sensor_bare (h : Fine F g u) (hu : F.ρ ≤ u^2) (hx : ‖x‖ ≤ F.ρ)
    (hf : PositiveSource f B) (z : Site) :
    Paid (F.region z u) (F.site f) (F.point (x + F.position z) - F.mask u z f (QFTInfra.LatticeMaximalCorrelation.shift z F.bare))
      (pointFee g * u^(1/4:ℝ)) := by
  have hr := h.ready
  have hρ := hr.smooth
  have hp := hr.positive.trans_le h.space
  have hs : u ≤ 1 := by linarith only [h.small]
  have hm : 2*g.price.U ≤ g.factor := le_max_left ..
  have hl := g.price.spin.compare (F := F) rfl h.time hρ
    (mul_pos two_pos hρ) (by linarith only [hr.large]) (u := u) ⟨hp,hs⟩
    (by linarith only [h.space,mul_le_mul_of_nonneg_right hm hρ.le])
    (show ‖x‖ + F.ρ ≤ 2*F.ρ by linarith only [hx])
  have he := hr.paid_terminal h.space h.small hf
    ((point_bounded hρ x).sub F.bare_bounded) (fun _ _ h' =>
      congrArg₂ (· - ·) ((h.sensor hx).localize h') (F.bare_support _ h')) z
  rw [shift_sub,Frame.mask_sub] at he
  have hk := g.price.spin.positive
  have ha := g.price.wall.pos
  have he' := he.mono (mul_le_mul_of_nonneg_left hl.2.1 ha.le)
  rw [Frame.point_shift]
  refine ((h.open_point hx hf z).trans he').mono ?_
  rw [pointFee,add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge hp hs (by norm_num)) g.positive.le) ?_
  have hh : 2*F.ρ/u ≤ 2*u :=
    (div_le_iff₀ hp).mpr (by linarith only [hu])
  calc
    _ ≤ g.price.A * (g.price.K * (2*u) * u^(-(3/4:ℝ))) := by gcongr
    _ = 2*g.price.A*g.price.K * (u^(1:ℝ) * u^(-(3/4:ℝ))) := by rw [rpow_one]; ring
    _ = _ := by rw [← rpow_add hp]; norm_num

theorem point_offset (h : Fine F g u) (hu : F.ρ ≤ u^2) (hx : ‖x‖ ≤ F.ρ)
    (hf : PositiveSource f B) (z : Site) :
    Paid (F.region z u) (F.site f) (F.point (x+F.position z) - F.point (F.position z))
      (2*pointFee g * u^(1/4:ℝ)) := by
  have he := sensor_bare h hu (x := 0) (by rw [norm_zero]; exact h.smooth.le) hf z
  rw [zero_add] at he
  rw [mul_assoc,two_mul]
  exact (sensor_bare h hu hx hf z).trans he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
