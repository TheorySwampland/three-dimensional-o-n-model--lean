module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Secant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Simultaneous affine increases of the individual precisions.
The derivative is needed only at interior times, and coordinates of
constant zero precision cause no singular factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher

open MeasureTheory Filter Finset
open Stress.Fixed.Construction.Posterior.Precision
open scoped Topology


variable {Ω K : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [CompactSpace Ω] [OpensMeasurableSpace Ω] [Fintype K]
    {X : K → Ω → ℝ} {u v : K → ℝ}

def amplitude (u v : K → ℝ) (t : ℝ) (i : K) := Real.sqrt (u i + t * v i)

def rate (u v : K → ℝ) (t : ℝ) (i : K) := v i / (2 * amplitude u v t i)

def curve (X : K → Ω → ℝ) (u v : K → ℝ) (t : ℝ) := draw X (amplitude u v t)

def total (μ : ProbabilityMeasure Ω) (X : K → Ω → ℝ) (u v : K → ℝ) (t : ℝ) :=
  ∑ i, v i * risk μ (curve X u v t) (X i)

omit [Fintype K] in
theorem amplitude_continuous (u v : K → ℝ) : Continuous (amplitude u v) :=
  continuous_pi fun _ => Real.continuous_sqrt.comp
    (continuous_const.add (continuous_id.mul continuous_const))

omit [Fintype K] in
theorem amplitude_derivative (hu : 0 ≤ u) (hv : 0 ≤ v) {t : ℝ} (ht : 0 < t) (i : K) :
    HasDerivAt (fun t => amplitude u v t i) (rate u v t i) t ∧
      rate u v t i * amplitude u v t i = v i / 2 := by

  by_cases h : v i = 0
  · simp [rate, amplitude, h]
    exact hasDerivAt_const _ _
  have hq : 0 < v i := lt_of_le_of_ne (hv i) (Ne.symm h)
  have hp : 0 < u i + t * v i := add_pos_of_nonneg_of_pos (hu i) (mul_pos ht hq)
  constructor
  · have he := (((hasDerivAt_id' t).mul_const (v i)).const_add (u i)).sqrt hp.ne'
    simpa only [amplitude, rate, one_mul] using he
  · have hk : 0 < amplitude u v t i := Real.sqrt_pos.mpr hp
    unfold rate
    field_simp

variable (μ : ProbabilityMeasure Ω) (hX : ∀ i, Continuous (X i))

include hX in
theorem total_continuous (u v : K → ℝ) : Continuous (total μ X u v) := by
  have hc := amplitude_continuous u v
  apply continuous_finsetSum
  intro i _
  apply continuous_const.mul
  exact continuous_risk μ (fun _ j => continuous_const.mul (hX j))
    (fun j _ => ((continuous_apply j).comp hc).mul continuous_const) (hX i)

include hX in
theorem curve_derivative (hu : 0 ≤ u) (hv : 0 ≤ v) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => energy μ (curve X u v s)) (-(total μ X u v t) / 2) t := by
  have he : -(total μ X u v t) / 2 =
      ∑ i, rate u v t i * gradient μ X (amplitude u v t) i := by
    rw [Fisher.total, ← sum_neg_distrib, sum_div]
    apply sum_congr rfl
    intro i _
    rw [gradient, ← mul_assoc, mul_neg, (amplitude_derivative hu hv ht i).2]
    unfold curve
    ring
  rw [he]
  exact energy_path μ hX (a := amplitude u v) (v := rate u v t)
    (fun i => (amplitude_derivative hu hv ht i).1)


include hX in
theorem integral_total (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∫ t in (0:ℝ)..1, total μ X u v t) =
      2 * (energy μ (curve X u v 0) - energy μ (curve X u v 1)) := by
  have hc : Continuous fun t => energy μ (curve X u v t) :=
    (energy_continuous μ hX).comp (amplitude_continuous u v)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn
    (fun _ ht => curve_derivative μ hX hu hv ht.1)
    (((total_continuous μ hX u v).neg.div_const 2).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_div, intervalIntegral.integral_neg] at he
  linarith only [he]

include hX in
theorem integrate_difference (ρ : ProbabilityMeasure Ω) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∫ t in (0:ℝ)..1, total μ X u v t - total ρ X u v t) =
      2 * ((energy ρ (curve X u v 1) - energy μ (curve X u v 1)) -
        (energy ρ (curve X u v 0) - energy μ (curve X u v 0))) := by
  rw [intervalIntegral.integral_sub ((total_continuous μ hX u v).intervalIntegrable _ _)
    ((total_continuous ρ hX u v).intervalIntegrable _ _),
    integral_total μ hX hu hv, integral_total ρ hX hu hv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher
end
