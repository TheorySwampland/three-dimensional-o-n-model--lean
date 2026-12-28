module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Unit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Lift

/-! All endpoint averages use the same free state at each stage.
The geometric support estimate is independent of this state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test

open Collision Filter
open FirstZero.Orbit (stage)
open FirstZero.Return (Tail)
open Cloud (Stage spot smooth_spot)
open Collision.Ring (Stack)
open Collision.Projection (Reading full field positive)
open Collision.Probe (Ends extra map_full map_field fold_le draw_le combine_le)
open Replica.Free (Legs)
open Pole (remote tip)

variable (U : Tail) (ν : Path) (z : UnitFn) (S : Stack) (k : ℕ) (R : ℝ) (W : Peak.Windows)
    {c : ℝ} (hc : 0 < c)
include hc

theorem lift_full :
    ∀ᶠ a in (stage U : Filter Stage), ∀ (L : Reading →ₗ[ℝ] ℝ) (C : ℝ),
      (∀ P N : Legs, Ends W R c a.2 k P N → L (extra (ν a.2) z S a.2 P N) ≤ C) →
      L (full (ν a.2) z S k R a) ≤ C := by
  filter_upwards [FirstZero.Orbit.Test.endpoint U k R W hc] with a ha L C he
  rw [map_full, Projection.applyWord]
  exact fold_le (Cloud.cube_prob ..) fun l hl hL =>
    fold_le (Cloud.cube_prob ..) fun i hi hI =>
      fold_le (Cloud.cube_prob ..) fun j hj hJ =>
        he _ _ (ha i j l hi hI hj hJ hl hL)

theorem lift_field {M : ℝ} (v w : ℝ × ℝ) (hv : Projection.positive v) (hw : Projection.positive w)
    (hv' : Evolution.size v ≤ M) (hw' : Evolution.size w ≤ M) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ (L : Reading →ₗ[ℝ] ℝ) (C : ℝ), 0 ≤ C →
      (∀ P N : Legs, Ends W R c a.2 k P N → L (extra (ν a.2) z S a.2 P N) ≤ C) →
      L (field (ν a.2) z S k R v w a) ≤ 2*M*(2*M*C) := by
  have hM : 0 ≤ M := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hv'
  filter_upwards [FirstZero.Orbit.Test.endpoint U k R W hc] with a ha L C hC he
  rw [map_field]
  refine fold_le (Cloud.cube_prob ..) fun l hl hL => ?_
  unfold Coupled.product
  refine combine_le hv hv' (by positivity) fun i j hij =>
    combine_le hw hw' hC fun r s hrs =>
      draw_le (Cloud.cube_prob ..) fun p hp hP =>
        draw_le (Cloud.cube_prob ..) fun q hq hQ => ?_
  exact he _ _ (ha p q l (hp.trans hij) hP (hq.trans hrs) hQ hl hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test
