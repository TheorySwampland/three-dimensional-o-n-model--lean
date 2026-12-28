module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Finite
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two exact vanishing moments for the curvature cutoff. A difference
of two dilations removes one moment and preserves every previous zero.
The lower cutoff can change sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature

open Filter Real Set MeasureTheory
open scoped Topology ContDiff

def moment (u : ℝ → ℝ) (p : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), u s * s ^ p

def dilate (a : ℝ) (u : ℝ → ℝ) (s : ℝ) : ℝ := u (s / a)

variable {u : ℝ → ℝ} {p a : ℝ}

theorem moment_dilate (u : ℝ → ℝ) (p : ℝ) (ha : 0 < a) :
    moment (dilate a u) p = a ^ (p + 1) * moment u p := by
  have he : (fun s => dilate a u s * s ^ p) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun s => a ^ p * (u (s * a⁻¹) * (s * a⁻¹) ^ p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [dilate, div_eq_mul_inv, mul_left_comm, ← Real.mul_rpow ha.le
      (mul_nonneg (le_of_lt hs) (inv_pos.mpr ha).le), mul_left_comm, mul_inv_cancel₀ ha.ne', mul_one]
  unfold moment
  rw [integral_congr_ae he, integral_const_mul,
    integral_comp_mul_right_Ioi (fun s => u s * s ^ p) 0 (inv_pos.mpr ha), zero_mul,
    smul_eq_mul, inv_inv, Real.rpow_add_one ha.ne', mul_assoc]

/-- Data for the lower endpoint, with the transition contained in
the interval from one to four. -/
structure Cutoff where
  w : ℝ → ℝ
  smooth : ContDiff ℝ ∞ w
  off : ∀ s ≤ 1, w s = 0
  on : ∀ s ≥ 4, w s = 1
  constant : moment w (-(5 / 2)) = 0
  linear : moment w (-(3 / 2)) = 0

private theorem bounded (hu : Continuous u) {r : ℝ}
    (ho : ∀ s ≤ 1, u s = 0) (hr : ∀ s ≥ r, u s = 1) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ s, |u s| ≤ M := by
  obtain ⟨M, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 1 r) hu.continuousOn
  refine ⟨max 1 M, le_max_left _ _, fun s => ?_⟩
  rcases le_total s 1 with hs | hs
  · rw [ho _ hs, abs_zero]
    exact le_max_of_le_left zero_le_one
  rcases le_total r s with ht | ht
  · rw [hr _ ht, abs_one]
    exact le_max_left _ _
  · rw [← Real.norm_eq_abs]
    exact le_max_of_le_right (hm _ ⟨hs, ht⟩)

theorem Cutoff.bound (w : Cutoff) : ∃ M : ℝ, 1 ≤ M ∧ ∀ s, |w.w s| ≤ M :=
  bounded w.smooth.continuous w.off w.on

private theorem integrable_moment (hu : Continuous u) {r : ℝ}
    (ho : ∀ s ≤ 1, u s = 0) (hr : ∀ s ≥ r, u s = 1) (ha : 0 < a) (hp : p < -1) :
    IntegrableOn (fun s => dilate a u s * s ^ p) (Ioi 0) := by
  obtain ⟨M, _, hm⟩ := bounded hu ho hr
  have hi := (integrable_indicator_iff measurableSet_Ioi).mpr
    ((integrableOn_Ioi_rpow_of_lt hp ha).const_mul M)
  refine hi.integrableOn.mono' (((hu.comp (continuous_id.div_const a)).measurable.mul
    (measurable_id.pow_const p)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs p)]
  by_cases h : a < s
  · rw [Set.indicator_of_mem (mem_Ioi.mpr h)]
    exact mul_le_mul_of_nonneg_right (hm _) (Real.rpow_pos_of_pos hs p).le
  · rw [Set.indicator_of_notMem (show s ∉ Ioi a from h), dilate,
      ho _ ((div_le_one ha).mpr (not_lt.mp h)), abs_zero, zero_mul]

theorem Cutoff.integrable (w : Cutoff) (ha : 0 < a) (hp : p < -1) :
    IntegrableOn (fun s => dilate a w.w s * s ^ p) (Ioi 0) :=
  integrable_moment w.smooth.continuous w.off w.on ha hp

private def adjust (p : ℝ) (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  (dilate (3 / 2) u s - (3 / 2 : ℝ) ^ (p + 1) * u s) / (1 - (3 / 2 : ℝ) ^ (p + 1))

private theorem adjust_smooth (p : ℝ) (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (adjust p u) := by
  unfold adjust dilate
  fun_prop

private theorem adjust_off (p : ℝ) (ho : ∀ s ≤ 1, u s = 0) (s : ℝ) (hs : s ≤ 1) :
    adjust p u s = 0 := by
  rw [adjust, dilate, ho _ (by linarith only [hs]), ho _ hs, mul_zero, sub_zero, zero_div]

private theorem adjust_on (hp : p < -1) {r : ℝ} (h₀ : 0 ≤ r) (hr : ∀ s ≥ r, u s = 1)
    (s : ℝ) (hs : 3 / 2 * r ≤ s) : adjust p u s = 1 := by
  have h := Real.rpow_lt_one_of_one_lt_of_neg (show 1 < (3 / 2 : ℝ) by norm_num)
    (show p + 1 < 0 by linarith)
  have h' : r ≤ s := by linarith only [hs, h₀]
  rw [adjust, dilate, hr _ ((le_div_iff₀' (by norm_num : 0 < (3 / 2 : ℝ))).mpr hs),
    hr _ h', mul_one, div_self (sub_pos.mpr h).ne']

private theorem adjust_moment (q : ℝ) (hu : Continuous u) {r : ℝ}
    (ho : ∀ s ≤ 1, u s = 0) (hr : ∀ s ≥ r, u s = 1) (hp : p < -1) :
    moment (adjust q u) p = ((3 / 2 : ℝ) ^ (p + 1) * moment u p -
      (3 / 2 : ℝ) ^ (q + 1) * moment u p) / (1 - (3 / 2 : ℝ) ^ (q + 1)) := by
  have hd := integrable_moment hu ho hr (show 0 < (3 / 2 : ℝ) by norm_num) hp
  have hi : IntegrableOn (fun s => u s * s ^ p) (Ioi 0) := by
    simpa only [dilate, div_one] using integrable_moment hu ho hr one_pos hp
  have he (s : ℝ) : adjust q u s * s ^ p =
      (dilate (3 / 2) u s * s ^ p - (3 / 2 : ℝ) ^ (q + 1) * (u s * s ^ p)) /
        (1 - (3 / 2 : ℝ) ^ (q + 1)) := by rw [adjust, div_mul_eq_mul_div, sub_mul, mul_assoc]
  rw [← moment_dilate u p (show 0 < (3 / 2 : ℝ) by norm_num)]
  unfold moment
  simp_rw [he]
  rw [integral_div, integral_sub hd (hi.const_mul _), integral_const_mul]

/-- Two nested dilation differences applied to one smooth step produce
both cancellations, while keeping the transition inside `[1,4]`. -/
theorem exists_cutoff : Nonempty Cutoff := by
  let v : ℝ → ℝ := fun s => smoothTransition (2 * (s - 1))
  have hv : ContDiff ℝ ∞ v := smoothTransition.contDiff.comp (by fun_prop)
  have ho (s : ℝ) (hs : s ≤ 1) : v s = 0 := smoothTransition.zero_of_nonpos (by linarith)
  have hr (s : ℝ) (hs : 3 / 2 ≤ s) : v s = 1 := smoothTransition.one_of_one_le (by linarith)
  have h₁ : -(5 / 2 : ℝ) < -1 := by norm_num
  have h₂ : -(3 / 2 : ℝ) < -1 := by norm_num
  let u := adjust (-(5 / 2)) v
  have hu : ContDiff ℝ ∞ u := adjust_smooth _ hv
  have hu₀ := adjust_off (-(5 / 2)) ho
  have hu₁ := adjust_on h₁ (by norm_num : (0 : ℝ) ≤ 3 / 2) hr
  have he : moment u (-(5 / 2)) = 0 := by
    unfold u
    rw [adjust_moment _ hv.continuous ho hr h₁, sub_self, zero_div]
  refine ⟨adjust (-(3 / 2)) u, adjust_smooth _ hu, adjust_off _ hu₀,
    fun s hs => adjust_on h₂ (by norm_num : (0 : ℝ) ≤ 3 / 2 * (3 / 2)) hu₁ s (by linarith only [hs]), ?_, ?_⟩
  · rw [adjust_moment _ hu.continuous hu₀ hu₁ h₁, he, mul_zero, mul_zero, sub_self, zero_div]
  · rw [adjust_moment _ hu.continuous hu₀ hu₁ h₂, sub_self, zero_div]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature
