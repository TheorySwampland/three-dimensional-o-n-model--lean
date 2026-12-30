module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Chain.Clock
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Borchers.Time

/-! The physical clock is analytic on the open upper half plane.
A strictly positive time gap removes the regular-space projection
from the operator on its right. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Ultra Recover
open Light.Plane (Framed)
open Equator.Rigid.Special.Axis

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (b : ℕ → Band) (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)

theorem probe_clock : Probe.Clock (time b hv ht) (origin b hv ht) where
  unit := origin_norm b hv ht
  zero := time_zero b hv ht
  add := time_add b hv ht
  adjoint := time_star b hv ht
  fixed := time_origin b hv ht
  bound := time_norm b hv ht
  strong := time_continuous b hv ht
  orbit x := Lower.Surface.strong_upper (time_continuous b hv ht x)
    (fun y => time_holomorphic b hv ht y x)

theorem realize_time {z : ℂ} (hz : 0 ≤ z.im) (x : Hilbert b hv ht) :
    realize b hv ht (time b hv ht z x) =
      (clock b t).evolution V z (realize b hv ht x) := by
  change (inject b hv ht (time b hv ht z x)).val = _
  rw [← inject_time b hv ht hz,Flow.dynamics_apply _ _ hz]
  rfl

variable {P : Light.Patch} {X : operators Wave.Layer}

theorem observe_bound (hp : Framed V t P) (hx : Wave.On V P X)
    (hc : ∀ᶠ i in V, ‖X.val i‖ ≤ 1) : ‖observe b hv ht X‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [← (inject b hv ht).norm_map,← inject_observe b hv ht hp hx]
  have h := ((clock b t).compress V X).le_of_opNorm_le
    ((clock b t).norm_compress V X zero_le_one hc) (inject b hv ht x)
  rwa [LinearIsometry.norm_map] at h

theorem heat_observe (hp : Framed V t P) (hx : Wave.On V P X)
    {z : ℂ} (hz : 0 < z.im) (x : Hilbert b hv ht) :
    realize b hv ht (time b hv ht z (observe b hv ht X x)) =
      (clock b t).evolution V z (operator V X (realize b hv ht x)) := by
  rw [realize_time b hv ht hz.le]
  change (clock b t).evolution V z (inject b hv ht (observe b hv ht X x)).val = _
  rw [← inject_observe b hv ht hp hx,Flow.compress_apply]
  exact (clock b t).evolution_project V hz _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
