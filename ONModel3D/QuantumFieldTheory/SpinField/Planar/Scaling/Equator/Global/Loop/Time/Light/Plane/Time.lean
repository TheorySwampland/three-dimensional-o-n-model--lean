module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Sector.Heat
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Holomorphic

/-! # Contractive analytic time evolution on the physical Hilbert space -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config}
open Ultra Recover

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν)
    (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)

open scoped ComplexConjugate

theorem heat_physical {z : ℂ} (hz : 0 ≤ z.im) {x : (clock hν t).regular V}
    (hx : x ∈ physical hν hv ht) : (clock hν t).dynamics V z x ∈ physical hν hv ht :=
  Sector.heat_mem _ _ _ _ (digits_atTop hv) hz hx

def time (z : ℂ) : Hilbert hν hv ht →L[ℂ] Hilbert hν hv ht :=
  pullback (inject hν hv ht) ((clock hν t).dynamics V z)

theorem inject_time {z : ℂ} (hz : 0 ≤ z.im) (x : Hilbert hν hv ht) :
    (clock hν t).dynamics V z (inject hν hv ht x) =
      inject hν hv ht (time hν hv ht z x) :=
  inject_pullback hν hv ht (heat_physical hν hv ht hz (inject_mem hν hv ht x))

theorem time_origin {z : ℂ} (hz : 0 ≤ z.im) :
    time hν hv ht z (origin hν hv ht) = origin hν hv ht := by
  apply (inject hν hv ht).injective
  rw [← inject_time hν hv ht hz,inject_origin,ground_fixed hν hv ht hz]

theorem time_zero : time hν hv ht 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply (inject hν hv ht).injective
  rw [← inject_time hν hv ht (by simp),Flow.dynamics_zero]
  rfl

theorem time_add {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) :
    time hν hv ht (z+w) = time hν hv ht z * time hν hv ht w := by
  apply ContinuousLinearMap.ext
  intro x
  apply (inject hν hv ht).injective
  rw [mul_apply_eq_comp,← inject_time hν hv ht (show 0 ≤ (z+w).im from add_nonneg hz hw),
    ← inject_time hν hv ht hz,← inject_time hν hv ht hw,Flow.dynamics_add _ _ hz hw]
  rfl

theorem time_star {z : ℂ} (hz : 0 ≤ z.im) :
    time hν hv ht (-conj z) = star (time hν hv ht z) := by
  rw [time,time,Flow.dynamics_star _ _ hz,pullback_star]

theorem time_norm {z : ℂ} (hz : 0 ≤ z.im) :
    ‖time hν hv ht z‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [← (inject hν hv ht).norm_map,← inject_time hν hv ht hz]
  exact (((clock hν t).dynamics V z).le_opNorm _).trans
    (mul_le_mul ((clock hν t).dynamics_bound V hz) ((inject hν hv ht).norm_map x).le
      (norm_nonneg _) zero_le_one)

theorem time_continuous (x : Hilbert hν hv ht) :
    ContinuousOn (fun z => time hν hv ht z x) {z : ℂ | 0 ≤ z.im} :=
  (inject hν hv ht).toContinuousLinearMap.adjoint.continuous.comp_continuousOn
    ((clock hν t).dynamics_continuous V (inject hν hv ht x))

theorem time_holomorphic (x y : Hilbert hν hv ht) :
    DifferentiableOn ℂ (fun z => ⟪x,time hν hv ht z y⟫_ℂ) {z : ℂ | 0 < z.im} := by
  simp_rw [time,pullback_inner]
  exact (clock hν t).holomorphic V (digits_atTop hv) _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
