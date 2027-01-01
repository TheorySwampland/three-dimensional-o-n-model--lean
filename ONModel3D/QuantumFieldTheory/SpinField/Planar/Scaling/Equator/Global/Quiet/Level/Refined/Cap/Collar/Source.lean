module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Collar.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The normalized compact magnetic vectors converge to the actual spherical source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Collar


open Critical Critical.Interaction Filter MeasureTheory Real Set
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

variable {Q : FieldLaw 2} {c Δ d T R : ℝ} {n : ℕ}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}

theorem valid (d : ℝ) (hT : 0 ≤ T) (n : ℕ) : Collision.Window (test d T n) :=
  ⟨compact d T n,(upper hT d n).nonneg⟩

theorem exhaust (hT : 0 ≤ T) (Δ : ℝ) :
    Exhausts Δ T (test (3-Δ) T) (future.indicator fun x => T * Sphere.weight (3-Δ) x) := by
  refine ⟨valid _ hT,fun n => (upper hT _ n).le,fun x => ?_⟩
  refine tendsto_const_nhds.congr' ?_
  by_cases hx : x ∈ future
  · have hp : 0 < height x := mul_pos hx (Sphere.weight_pos _ _)
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hp).eventually_ge_atTop 2] with n hn
    change _ = cutoff _ _ _ _
    rw [indicator_of_mem hx,cutoff,smoothTransition.one_of_one_le (by linarith only [hn]),mul_one]
  exact Eventually.of_forall fun n => (indicator_of_notMem hx _).trans
    (image_eq_zero_of_notMem_tsupport (fun hi => hx (support _ _ n hi))).symm

theorem reads (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ) (hT : 0 ≤ T) (n : ℕ) :
    DensityReads hu (future.indicator ⇑(test (3-Δ) T n)) (Level.reading hu (test (3-Δ) T n)) := by
  refine ⟨T,fun _ => test (3-Δ) T n,⟨fun _ => valid _ hT n,fun _ => (upper hT _ n).le,
    fun x => ?_⟩,tendsto_const_nhds⟩
  have he : future.indicator ⇑(test (3-Δ) T n) x = test (3-Δ) T n x := by
    by_cases hx : x ∈ future
    · rw [indicator_of_mem hx]
    rw [indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport (fun hi => hx (support _ _ _ hi))]
  rw [he]
  exact tendsto_const_nhds

variable (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hg : FirstZero.RegularLaw (Q.map fun w => c • w)) (hT : 0 < T)

include hΔ hg hT in
theorem finite (n : ℕ) :
    MemLp (fun w => exp (Level.reading hu (test (3-Δ) T n) w)) 2 Q.toMeasure :=
  (reads hu hT.le n).exp_mem hΔ hg (upper hT.le _ n) hT

def source (n : ℕ) := fieldSource (finite hu hΔ hg hT n)

theorem limit (h₀ : Δ ∈ Ioo (0:ℝ) (3/2))
    (hn : 0 < ‖expVector ((spherical_reads hu h₀ hT.le).exp_mem hΔ hg (Upper.spherical _ hT.le) hT)‖) :
    Tendsto (source hu hΔ hg hT) atTop
      (𝓝 (fieldSource ((spherical_reads hu h₀ hT.le).exp_mem hΔ hg (Upper.spherical _ hT.le) hT))) :=
  Strong.fieldSource_limit (mul_pos hT (prepareScale_pos Δ))
    ((spherical_reads hu h₀ hT.le).limit h₀ (exhaust hT.le Δ)) _
    (finite hu hΔ hg hT) hn ((spherical_reads hu h₀ hT.le).control hΔ hg (Upper.spherical _ hT.le) hT)
    (fun n => (reads hu hT.le n).control hΔ hg (upper hT.le _ n) hT)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Collar
end
