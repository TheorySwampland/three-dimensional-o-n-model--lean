module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!
# Averaging intervals for Gevrey windows

The averaging widths form a summable power law. Each average is a
contraction for the supremum distance, and its derivative is a single
finite difference.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Gevrey

open MeasureTheory Set Filter
open scoped Topology

variable {a s : ℝ} {f g : ℝ → ℝ}

def width (s : ℝ) (k : ℕ) := (((k+1 : ℕ) : ℝ)^s)⁻¹

def tail (s : ℝ) (k : ℕ) := ∑' n, width s (k+n)

theorem width_pos (s : ℝ) (k : ℕ) : 0 < width s k := by
  unfold width
  positivity

theorem tail_summable (hs : 1 < s) (k : ℕ) : Summable fun n => width s (k+n) := by
  have hi : Function.Injective (fun n : ℕ => k+n+1) := by
    intro m n he
    exact Nat.add_left_cancel (Nat.add_right_cancel he)
  exact (Real.summable_nat_rpow_inv.mpr hs).comp_injective hi

theorem tail_nonneg (s : ℝ) (k : ℕ) : 0 ≤ tail s k :=
  tsum_nonneg fun _ => (width_pos _ _).le

theorem tail_step (hs : 1 < s) (k : ℕ) : tail s k = width s k + tail s (k+1) := by
  rw [tail, (tail_summable hs k).tsum_eq_zero_add, tail]
  simp only [add_zero, Nat.add_succ, Nat.succ_add]

def mean (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := a⁻¹ * ∫ y in (x-a)..x, f y

theorem derivative_mean (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (mean a f) (a⁻¹ * (f x - f (x-a))) x := by
  let F := fun t => ∫ y in (0:ℝ)..t, f y
  have hF (t) : HasDerivAt F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have he : mean a f = fun t => a⁻¹ * (F t - F (t-a)) := by
    funext t
    unfold mean F
    rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable 0 t)
      (hf.intervalIntegrable 0 (t-a))]
  rw [he]
  have h := (hF (x-a)).comp x ((hasDerivAt_id' x).sub_const a)
  rw [mul_one] at h
  exact ((hF x).sub h).const_mul _

theorem continuous_mean (hf : Continuous f) (a : ℝ) : Continuous (mean a f) :=
  continuous_iff_continuousAt.mpr fun x => (derivative_mean hf a x).continuousAt

theorem mean_const (ha : 0 < a) (c x : ℝ) : mean a (fun _ => c) x = c := by
  rw [mean, intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel,
    inv_mul_cancel_left₀ ha.ne']

theorem monotone (ha : 0 < a) (hf : Continuous f) (hg : Continuous g) {x : ℝ}
    (h : ∀ y ∈ Icc (x-a) x, f y ≤ g y) : mean a f x ≤ mean a g x :=
  mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (sub_le_self x ha.le)
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h) (inv_nonneg.mpr ha.le)

theorem contraction (ha : 0 < a) (hf : Continuous f) (hg : Continuous g) {x r : ℝ}
    (h : ∀ y ∈ Icc (x-a) x, |f y - g y| ≤ r) :
    |mean a f x - mean a g x| ≤ r := by
  rw [mean, mean, ← mul_sub, ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _), abs_mul, abs_of_pos (inv_pos.mpr ha)]
  have hb : ‖∫ y in (x-a)..x, f y - g y‖ ≤ r * |x - (x-a)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => by
      rw [uIoc_of_le (sub_le_self x ha.le)] at hy
      exact (Real.norm_eq_abs _).trans_le (h _ (Ioc_subset_Icc_self hy))
  rw [Real.norm_eq_abs, sub_sub_cancel, abs_of_pos ha] at hb
  exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr ha.le)).trans_eq
    (by rw [mul_comm r a, inv_mul_cancel_left₀ ha.ne'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Gevrey
end
