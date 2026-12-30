module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Hilbert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Sector.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Holomorphic

/-! Analytic time translation on the varying-temperature vacuum sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Ultra Recover

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (b : ℕ → Band) (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)

open scoped ComplexConjugate

theorem heat_physical {z : ℂ} (hz : 0 ≤ z.im) {x : (clock b t).regular V}
    (hx : x ∈ physical b hv ht) : (clock b t).dynamics V z x ∈ physical b hv ht :=
  Sector.heat_mem _ _ _ _ (digits_atTop hv) hz hx

def time (z : ℂ) : Hilbert b hv ht →L[ℂ] Hilbert b hv ht :=
  pullback (inject b hv ht) ((clock b t).dynamics V z)

theorem inject_time {z : ℂ} (hz : 0 ≤ z.im) (x : Hilbert b hv ht) :
    (clock b t).dynamics V z (inject b hv ht x) =
      inject b hv ht (time b hv ht z x) :=
  inject_pullback b hv ht (heat_physical b hv ht hz (inject_mem b hv ht x))

theorem time_origin {z : ℂ} (hz : 0 ≤ z.im) :
    time b hv ht z (origin b hv ht) = origin b hv ht := by
  apply (inject b hv ht).injective
  rw [← inject_time b hv ht hz,inject_origin,ground_fixed b hv ht hz]

theorem time_zero : time b hv ht 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply (inject b hv ht).injective
  rw [← inject_time b hv ht (by simp),Flow.dynamics_zero]
  rfl

theorem time_add {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) :
    time b hv ht (z+w) = time b hv ht z * time b hv ht w := by
  apply ContinuousLinearMap.ext
  intro x
  apply (inject b hv ht).injective
  rw [mul_apply_eq_comp,← inject_time b hv ht (show 0 ≤ (z+w).im from add_nonneg hz hw),
    ← inject_time b hv ht hz,← inject_time b hv ht hw,Flow.dynamics_add _ _ hz hw]
  rfl

theorem time_star {z : ℂ} (hz : 0 ≤ z.im) :
    time b hv ht (-conj z) = star (time b hv ht z) := by
  rw [time,time,Flow.dynamics_star _ _ hz,pullback_star]

theorem time_norm {z : ℂ} (hz : 0 ≤ z.im) :
    ‖time b hv ht z‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [← (inject b hv ht).norm_map,← inject_time b hv ht hz]
  exact (((clock b t).dynamics V z).le_opNorm _).trans
    (mul_le_mul ((clock b t).dynamics_bound V hz) ((inject b hv ht).norm_map x).le
      (norm_nonneg _) zero_le_one)

theorem time_continuous (x : Hilbert b hv ht) :
    ContinuousOn (fun z => time b hv ht z x) {z : ℂ | 0 ≤ z.im} :=
  (inject b hv ht).toContinuousLinearMap.adjoint.continuous.comp_continuousOn
    ((clock b t).dynamics_continuous V (inject b hv ht x))

theorem time_holomorphic (x y : Hilbert b hv ht) :
    DifferentiableOn ℂ (fun z => ⟪x,time b hv ht z y⟫_ℂ) {z : ℂ | 0 < z.im} := by
  simp_rw [time,pullback_inner]
  exact (clock b t).holomorphic V (digits_atTop hv) _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
