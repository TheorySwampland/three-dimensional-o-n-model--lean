module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Window
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The total variation of each smooth cutoff is independent of its
moving radius. Their derivatives live on the two transition intervals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange

open Curvature Filter Real Set MeasureTheory
open scoped Topology ContDiff

def left (w : Cutoff) (x : ℝ) : ℝ → ℝ := dilate (exp (-x)) w.w

def mask (w : Cutoff) (x : ℝ) : ℝ → ℝ := left w x * upper x

def variation (f : ℝ → ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), |deriv f s|

theorem variation_nonneg (f : ℝ → ℝ) : 0 ≤ variation f := integral_nonneg fun _ => abs_nonneg _

theorem variation_dilate (f : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    variation (dilate a f) = variation f := by
  have he : dilate a f = fun s => f (a⁻¹ * s) := by
    funext s
    rw [dilate, div_eq_inv_mul]
  rw [he, variation, variation]
  simp_rw [deriv_comp_mul_left, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr ha)]
  rw [integral_const_mul, ← smul_eq_mul, integral_comp_mul_left_Ioi'
    (fun s => |deriv f s|) 0 (inv_pos.mpr ha), mul_zero]

theorem left_variation (w : Cutoff) (x : ℝ) : variation (left w x) = variation w.w :=
  variation_dilate _ (exp_pos _)

theorem upper_variation (x : ℝ) : variation (upper x) = variation (upper 0) := by
  have he : upper x = dilate (exp x) (upper 0) := by
    funext s
    rw [dilate, upper, upper, exp_zero, div_one]
  rw [he, variation_dilate _ (exp_pos _)]

variable {x s : ℝ}

theorem left_off (w : Cutoff) (hs : s ≤ exp (-x)) : left w x s = 0 :=
  w.off _ ((div_le_one (exp_pos _)).mpr hs)

theorem left_on (w : Cutoff) (hs : 4 * exp (-x) ≤ s) : left w x s = 1 :=
  w.on _ ((le_div_iff₀ (exp_pos _)).mpr hs)

theorem left_smooth (w : Cutoff) (x : ℝ) : ContDiff ℝ 1 (left w x) :=
  (w.smooth.of_le (by simp)).comp (contDiff_id.div_const _)

theorem upper_smooth (x : ℝ) : ContDiff ℝ 1 (upper x) :=
  smoothTransition.contDiff.comp (by fun_prop)

theorem mask_smooth (w : Cutoff) (x : ℝ) : ContDiff ℝ 1 (mask w x) :=
  (left_smooth w x).mul (upper_smooth x)

theorem left_deriv (w : Cutoff) (hs : deriv (left w x) s ≠ 0) :
    s ∈ Icc (exp (-x)) (4 * exp (-x)) := by
  constructor
  · by_contra! h
    have hc : left w x =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with t ht using left_off w ht.le
    exact hs (hc.deriv_eq.trans (deriv_const _ _))
  · by_contra! h
    have hc : left w x =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [lt_mem_nhds h] with t ht using left_on w ht.le
    exact hs (hc.deriv_eq.trans (deriv_const _ _))

theorem upper_deriv (hs : deriv (upper x) s ≠ 0) :
    s ∈ Icc (exp x / 2) (exp x) := by
  constructor
  · by_contra! h
    have hc : upper x =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [gt_mem_nhds h] with t ht
      exact upper_one (by linarith only [ht])
    exact hs (hc.deriv_eq.trans (deriv_const _ _))
  · by_contra! h
    have hc : upper x =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [lt_mem_nhds h] with t ht using upper_zero ht.le
    exact hs (hc.deriv_eq.trans (deriv_const _ _))

theorem integrable_left_deriv (w : Cutoff) (x : ℝ) :
    IntegrableOn (deriv (left w x)) (Ioi 0) := by
  have hi : HasCompactSupport (deriv (left w x)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun _ hs => left_deriv w hs)
  exact ((left_smooth w x).continuous_deriv_one.integrable_of_hasCompactSupport hi).integrableOn

theorem integrable_upper_deriv (x : ℝ) : IntegrableOn (deriv (upper x)) (Ioi 0) := by
  have hi : HasCompactSupport (deriv (upper x)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun _ hs => upper_deriv hs)
  exact ((upper_smooth x).continuous_deriv_one.integrable_of_hasCompactSupport hi).integrableOn

theorem mask_support (w : Cutoff) (hs : mask w x s ≠ 0) :
    s ∈ Icc (exp (-x)) (exp x) := by
  rw [mask, Pi.mul_apply] at hs
  exact ⟨le_of_not_ge fun h => hs (by rw [left_off w h, zero_mul]),
    le_of_not_ge fun h => hs (by rw [upper_zero h, mul_zero])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange
