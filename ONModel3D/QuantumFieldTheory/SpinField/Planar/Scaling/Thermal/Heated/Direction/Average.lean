module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Ball
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Integrate a finite list of real directional derivatives over
the unit ball. Only the original function is required to be measurable
in the direction. Its higher derivatives inherit measurability from
ordinary real difference quotients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Direction

open Filter MeasureTheory Set
open Heat.Ball (unit mass positive)
open QFTInfra.Foundation (Point)
open scoped Topology

def interval := Ioo (-1:ℝ) 2

abbrev Family := ℕ → ℝ → Point 2 → ℝ

def mean (F : Family) (k : ℕ) (x : ℝ) : ℝ := mass⁻¹ * ∫ v in unit, F k x v

structure Bounds (n : ℕ) (B : ℝ) (F : Family) : Prop where
  initial : ∀ x ∈ interval, AEStronglyMeasurable (F 0 x) (volume.restrict unit)
  size : ∀ k ≤ n, ∀ x ∈ interval, ∀ v ∈ unit, ‖F k x v‖ ≤ B
  derivative : ∀ k < n, ∀ x ∈ interval, ∀ v ∈ unit,
    HasDerivAt (fun t => F k t v) (F (k+1) x v) x

variable {n k : ℕ} {B x : ℝ} {F : Family}

theorem Bounds.measurable (h : Bounds n B F) (hk : k ≤ n) (hx : x ∈ interval) :
    AEStronglyMeasurable (F k x) (volume.restrict unit) := by
  induction k generalizing x with
  | zero => exact h.initial x hx
  | succ k ih =>
    classical
    have hk' := Nat.le_of_succ_le hk
    let q (t : ℝ) (v : Point 2) :=
      if x+t ∈ interval then t⁻¹ • (F k (x+t) v - F k x v) else (0:ℝ)
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ)) (f := q) (fun t => ?_) ?_
    · by_cases ht : x+t ∈ interval
      · simpa only [q,ite_eq_left ht] using!
          ((ih hk' ht).sub (ih hk' hx)).const_smul t⁻¹
      simpa only [q,ite_eq_right ht] using!
        (aestronglyMeasurable_const (b := (0:ℝ)) (μ := volume.restrict unit))
    filter_upwards [ae_restrict_mem (show MeasurableSet unit from measurableSet_closedBall)]
      with v hv
    refine (h.derivative k hk x hx v hv).tendsto_slope_zero.congr' ?_
    have ht : Tendsto (fun t : ℝ => x+t) (𝓝[≠] 0) (𝓝 x) := by
      simpa only [add_zero] using!
        (tendsto_id.mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ) (a := 0))).const_add x
    filter_upwards [ht (isOpen_Ioo.mem_nhds hx)] with t htx using (ite_eq_left htx).symm

theorem Bounds.average (h : Bounds n B F) (hk : k ≤ n) (hx : x ∈ interval) :
    ‖mean F k x‖ ≤ B := by
  have : IsFiniteMeasure (volume.restrict unit) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have hi := norm_integral_le_of_norm_le_const (μ := volume.restrict unit) (f := F k x)
    ((ae_restrict_mem (show MeasurableSet unit from measurableSet_closedBall)).mono
      (h.size k hk x hx))
  rw [measureReal_restrict_apply_univ,show volume.real unit = mass from rfl] at hi
  rw [mean,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr positive.le)]
  exact (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr positive.le)).trans_eq
    (by rw [mul_left_comm,inv_mul_cancel₀ positive.ne',mul_one])

theorem Bounds.differentiate (h : Bounds n B F) (hk : k < n) (hx : x ∈ interval) :
    HasDerivAt (mean F k) (mean F (k+1) x) x := by
  have : IsFiniteMeasure (volume.restrict unit) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have hu := ae_restrict_mem (show MeasurableSet unit from measurableSet_closedBall) (μ := volume)
  have hi : Integrable (F k x) (volume.restrict unit) :=
    .of_bound (h.measurable hk.le hx) B (hu.mono (h.size k hk.le x hx))
  have hm : interval ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict unit) (F := F k) (F' := F (k+1)) (bound := fun _ => B) hm
    (eventually_mem_set.mpr hm |>.mono fun _ ht => h.measurable hk.le ht)
    hi (h.measurable hk hx)
    (hu.mono fun v hv t ht => h.size _ hk t ht v hv) (integrable_const _)
    (hu.mono fun v hv t ht => h.derivative k hk t ht v hv)
  exact hd.2.const_mul mass⁻¹

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Direction
