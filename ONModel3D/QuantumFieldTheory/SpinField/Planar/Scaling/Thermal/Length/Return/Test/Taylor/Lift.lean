module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Terms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.General
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Taylor.Lift

/-! The two dose stacks are tested on the same state and the same
endpoint words before taking the absolute value. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test

open Collision Filter
open FirstZero.Orbit (stage)
open FirstZero.Return (Tail)
open Cloud (Stage)
open Collision.Ring (Stack)
open Collision.Projection (Reading)
open Collision.Probe (Ends extra map_scale map_field draw_diff)
open Replica.Free (Legs)

theorem lift_difference_at (U : Tail) (ν : Path) (z : UnitFn) (Γ : Ring.Gauge)
    (S H : Stack) (k : ℕ) {R : ℝ} (hr : 0 < R) (W : Peak.Windows) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ (v w : ℝ × ℝ) (L J : Reading →ₗ[ℝ] ℝ) (E : ℝ),
      (∀ P N : Legs, Ends W R W.r a.2 k P N →
        |L (extra (ν a.2) z S a.2 P N) - J (extra (ν a.2) z H a.2 P N)| ≤ E) →
      |L (Projection.mainAt (ν a.2) z Γ S k R v w a) - J (Projection.mainAt (ν a.2) z Γ H k R v w a)| ≤
        Projection.coefficient k / Projection.unitAt Γ R k *
          (2 * Evolution.size v * (2 * Evolution.size w * E)) := by
  have hs := div_pos (Projection.coefficient_pos k) (Projection.unit_pos_at Γ hr k)
  filter_upwards [FirstZero.Orbit.Test.endpoint U k R W W.pos] with a ha v w L J E he
  unfold Projection.mainAt Projection.scaleReading
  rw [map_scale, map_scale, map_field, map_field, ← mul_sub, abs_mul, abs_of_pos hs]
  refine mul_le_mul_of_nonneg_left ?_ hs.le
  refine Projection.fold_bound (Cloud.cube_prob ..) fun l hl hL => ?_
  refine Coupled.product_bound v w fun i j r s hij hrs => ?_
  refine draw_diff (Cloud.cube_prob ..) (Cloud.cube_prob ..) fun p q hp hq hP hQ => ?_
  exact he _ _ (ha p q l (hp.trans hij) hP (by omega) hQ hl hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test
