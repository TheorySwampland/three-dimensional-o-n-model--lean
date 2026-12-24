module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Quasi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The law of the environment under the rotation of one spin inside the quadrant.
The density is the product of the ratios of the partition functions of both
colours, continuity/scalar-variance/field.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory
open Color
open Mark (Axes)
open Local (p_swirl q_swirl)
open Directional (adjacent)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped InnerProductSpace ENNReal

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {x : Site}
  {t : ℝ} {σ η : SpinConfiguration N} {b c : Bool} {H : SpinConfiguration N → ℝ≥0∞}

/-- The environments which stay inside the quadrant when the angle at x grows by t. -/
def ahead (E : Axes N) (x : Site) (t : ℝ) : Set (SpinConfiguration N) :=
  {η | 0 < amplitude E.p η x ∧ 0 < amplitude E.q η x ∧
    0 < amplitude E.p η x * Real.cos t - amplitude E.q η x * Real.sin t}

/-- The environments reached from the quadrant when the angle at x grows by t. -/
def behind (E : Axes N) (x : Site) (t : ℝ) : Set (SpinConfiguration N) :=
  {η | 0 < amplitude E.p η x ∧ 0 < amplitude E.q η x ∧
    0 < amplitude E.q η x * Real.cos t - amplitude E.p η x * Real.sin t}

/-- The density of the law of the environment before the angle at x has grown by t. -/
def back (β : ℝ) (E : Axes N) (x : Site) (t : ℝ) (η : SpinConfiguration N) : ℝ :=
  tilt β (amplitude E.p η) x (amplitude E.p η x * Real.cos t + amplitude E.q η x * Real.sin t) *
    tilt β (amplitude E.q η) x (amplitude E.q η x * Real.cos t - amplitude E.p η x * Real.sin t)

theorem sign_mul_pos {r : ℝ} (hr : 0 < r) : 0 < sign b * (sign c * r) ↔ b = c := by
  cases b <;> cases c <;> simp [sign, hr, hr.le]

theorem twistWeight_eq (β : ℝ) (E : Axes N) (x : Site) (t : ℝ) (σ : SpinConfiguration N) :
    twistWeight β E x t σ =
      (coordinate E.p σ x * Real.cos t + coordinate E.q σ x * Real.sin t - coordinate E.p σ x) *
          (β * ∑ y ∈ adjacent x, coordinate E.p σ y) +
        (coordinate E.q σ x * Real.cos t - coordinate E.p σ x * Real.sin t - coordinate E.q σ x) *
          (β * ∑ y ∈ adjacent x, coordinate E.q σ y) := by
  have h (w : SpinSpace N) : ⟪(swirl E (-t) (σ x)).val - (σ x).val, w⟫_ℝ =
      (coordinate E.p σ x * Real.cos t + coordinate E.q σ x * Real.sin t - coordinate E.p σ x) *
          ⟪E.p, w⟫_ℝ +
        (coordinate E.q σ x * Real.cos t - coordinate E.p σ x * Real.sin t -
          coordinate E.q σ x) * ⟪E.q, w⟫_ℝ := by
    have h1 : (swirl E (-t) (σ x)).val - (σ x).val =
        (coordinate E.p σ x * Real.cos t + coordinate E.q σ x * Real.sin t -
          coordinate E.p σ x) • E.p +
        (coordinate E.q σ x * Real.cos t - coordinate E.p σ x * Real.sin t -
          coordinate E.q σ x) • E.q := by
      change E.join _ _ _ - _ = _
      simp only [Axes.join, Axes.base, Real.cos_neg, Real.sin_neg, coordinate]
      module
    rw [h1, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simp only [twistWeight, h, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [coordinate]
  ring

/-- The part with given signs before the rotation. -/
def early (E : Axes N) (x : Site) (t : ℝ) (H : SpinConfiguration N → ℝ≥0∞) (b c : Bool)
    (σ : SpinConfiguration N) : ℝ≥0∞ :=
  if 0 < sign b * coordinate E.p σ x ∧ 0 < sign c * coordinate E.q σ x ∧
    0 < sign b * coordinate E.p σ x * Real.cos t - sign c * coordinate E.q σ x * Real.sin t
  then H (swirlAt E x t (cover E σ)) else 0

/-- The part with given signs after the rotation. -/
def late (E : Axes N) (x : Site) (t : ℝ) (H : SpinConfiguration N → ℝ≥0∞) (b c : Bool)
    (σ : SpinConfiguration N) : ℝ≥0∞ :=
  if 0 < sign b * coordinate E.p σ x ∧ 0 < sign c * coordinate E.q σ x ∧
    0 < sign c * coordinate E.q σ x * Real.cos t - sign b * coordinate E.p σ x * Real.sin t
  then H (cover E σ) else 0

theorem abs_of_sign {r : ℝ} (h : 0 < sign b * r) : |r| = sign b * r := by
  rw [← abs_of_pos h, abs_mul, Frozen.sign_abs, one_mul]

/-- The rotation carries one part to the other. -/
theorem late_swirlAt (hs : 0 ≤ Real.sin t) (hc : 0 < Real.cos t) (H : SpinConfiguration N → ℝ≥0∞)
    (b c : Bool) (σ : SpinConfiguration N) :
    late E x t H b c (swirlAt E x (sign b * sign c * t) σ) = early E x t H b c σ := by
  have hb := sign_sq b
  have hc' := sign_sq c
  have h1 : Real.cos (sign b * sign c * t) = Real.cos t := by cases b <;> cases c <;> simp [sign]
  have h2 : Real.sin (sign b * sign c * t) = sign b * sign c * Real.sin t := by
    cases b <;> cases c <;> simp [sign]
  have hu : sign b * coordinate E.p (swirlAt E x (sign b * sign c * t) σ) x =
      sign b * coordinate E.p σ x * Real.cos t - sign c * coordinate E.q σ x * Real.sin t := by
    simp only [coordinate, swirlAt_self, p_swirl, h1, h2]
    linear_combination -(⟪E.q, (σ x).val⟫_ℝ * sign c * Real.sin t) * hb
  have hv : sign c * coordinate E.q (swirlAt E x (sign b * sign c * t) σ) x =
      sign b * coordinate E.p σ x * Real.sin t + sign c * coordinate E.q σ x * Real.cos t := by
    simp only [coordinate, swirlAt_self, q_swirl, h1, h2]
    linear_combination (⟪E.p, (σ x).val⟫_ℝ * sign b * Real.sin t) * hc'
  set u := sign b * coordinate E.p σ x with hudef
  set v := sign c * coordinate E.q σ x with hvdef
  have hk := Real.cos_sq_add_sin_sq t
  unfold late early
  rw [hu, hv]
  have hiff : (0 < u * Real.cos t - v * Real.sin t ∧ 0 < u * Real.sin t + v * Real.cos t ∧
      0 < (u * Real.sin t + v * Real.cos t) * Real.cos t -
        (u * Real.cos t - v * Real.sin t) * Real.sin t) ↔
      (0 < u ∧ 0 < v ∧ 0 < u * Real.cos t - v * Real.sin t) := by
    have h3 : (u * Real.sin t + v * Real.cos t) * Real.cos t -
        (u * Real.cos t - v * Real.sin t) * Real.sin t = v := by linear_combination v * hk
    rw [h3]
    constructor
    · rintro ⟨h4, h5, h6⟩
      refine ⟨?_, h6, h4⟩
      have h7 : u = (u * Real.cos t - v * Real.sin t) * Real.cos t +
          (u * Real.sin t + v * Real.cos t) * Real.sin t := by linear_combination -u * hk
      rw [h7]
      exact add_pos_of_pos_of_nonneg (mul_pos h4 hc) (mul_nonneg h5.le hs)
    · rintro ⟨h4, h5, h6⟩
      exact ⟨h6, add_pos_of_nonneg_of_pos (mul_nonneg h4.le hs) (mul_pos h5 hc), h5⟩
  by_cases h : 0 < u ∧ 0 < v ∧ 0 < u * Real.cos t - v * Real.sin t
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    refine congrArg H (funext fun y => ?_)
    by_cases hy : y = x
    · subst hy
      rw [swirlAt_self]
      have hp := hiff.mpr h
      have h4 := abs_of_sign (hu ▸ hp.1)
      have h5 := abs_of_sign (hv ▸ hp.2.1)
      have h6 := abs_of_sign (r := coordinate E.p σ y) (hudef ▸ h.1)
      have h7 := abs_of_sign (r := coordinate E.q σ y) (hvdef ▸ h.2.1)
      rw [hu] at h4
      rw [hv] at h5
      refine E.ext_spin ?_ ?_ ?_
      · change E.base (E.fold _).val = E.base (swirl E t (E.fold _)).val
        rw [base_fold, base_swirl, base_fold, swirlAt_self, base_swirl]
      · change ⟪E.p, (E.fold _).val⟫_ℝ = ⟪E.p, (swirl E t (E.fold _)).val⟫_ℝ
        rw [p_fold, p_swirl, p_fold, q_fold]
        change |coordinate E.p _ y| = |coordinate E.p σ y| * _ - |coordinate E.q σ y| * _
        rw [h4, h6, h7]
      · change ⟪E.q, (E.fold _).val⟫_ℝ = ⟪E.q, (swirl E t (E.fold _)).val⟫_ℝ
        rw [q_fold, q_swirl, p_fold, q_fold]
        change |coordinate E.q _ y| = |coordinate E.p σ y| * _ + |coordinate E.q σ y| * _
        rw [h5, h6, h7]
    · rw [swirlAt_of_ne hy]
      change E.fold _ = E.fold _
      rw [swirlAt_of_ne hy]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
