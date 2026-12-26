module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Terms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.General
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Taylor.Lift

/-! Subtract the two readings at the same sampled endpoints, then
bound the signed channel weights by their absolute sizes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test

open Collision Filter
open Return (Tail)
open Cloud (Stage)
open Collision.Ring (Stack)
open Collision.Projection (Reading)
open Collision.Probe (Ends extra map_scale map_field draw_diff)
open Replica.Free (Legs)

theorem lift_difference_at (U : Tail) (ν : State) (z : UnitFn) (Γ : Ring.Gauge)
    (S H : Stack) (k : ℕ) {R : ℝ} (hr : 0 < R) (W : Peak.Windows) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ (v w : ℝ × ℝ) (L J : Reading →ₗ[ℝ] ℝ) (E : ℝ),
      (∀ P N : Legs, Ends W R W.r a.2 k P N →
        |L (extra ν z S a.2 P N) - J (extra ν z H a.2 P N)| ≤ E) →
      |L (Projection.mainAt ν z Γ S k R v w a) - J (Projection.mainAt ν z Γ H k R v w a)| ≤
        Projection.coefficient k / Projection.unitAt Γ R k *
          (2 * Evolution.size v * (2 * Evolution.size w * E)) := by
  have hs := div_pos (Projection.coefficient_pos k) (Projection.unit_pos_at Γ hr k)
  filter_upwards [endpoint U k R W W.pos] with a ha v w L J E he
  unfold Projection.mainAt Projection.scaleReading
  rw [map_scale, map_scale, map_field, map_field, ← mul_sub, abs_mul, abs_of_pos hs]
  refine mul_le_mul_of_nonneg_left ?_ hs.le
  refine Projection.fold_bound (Cloud.cube_prob ..) fun l hl hL => ?_
  refine Coupled.product_bound v w fun i j r s hij hrs => ?_
  refine draw_diff (Cloud.cube_prob ..) (Cloud.cube_prob ..) fun p q hp hq hP hQ => ?_
  exact he _ _ (ha p q l (hp.trans hij) hP (by omega) hQ hl hL)

theorem lift_difference (U : Tail) (ν : State) (z : UnitFn) (Δ : ℝ) (S H : Stack) (k : ℕ)
    {R : ℝ} (hr : 0 < R) (W : Peak.Windows) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ (v w : ℝ × ℝ) (L J : Reading →ₗ[ℝ] ℝ) (E : ℝ),
      (∀ P N : Legs, Ends W R W.r a.2 k P N →
        |L (extra ν z S a.2 P N) - J (extra ν z H a.2 P N)| ≤ E) →
      |L (Projection.main ν z Δ S k R v w a) - J (Projection.main ν z Δ H k R v w a)| ≤
        Projection.coefficient k / Projection.unit Δ R k *
          (2 * Evolution.size v * (2 * Evolution.size w * E)) :=
  lift_difference_at U ν z (Ring.homogeneous Δ) S H k hr W

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test
