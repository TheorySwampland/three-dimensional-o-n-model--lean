module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Potential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The equation of the marked potential in the amplitude at its own site, in the
classical sense, for every environment in which the mean sign at the site is
positive. The conditional covariance of the signs has removed the source, up to
the derivative of the conditional means, continuity/scalar-variance/potential.md
(4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Function
open Directional (adjacent)

variable {β s R : ℝ} {a : Site → ℝ} {Q : Finset Site} {g : Site → ℝ} {x y : Site}

/-- The derivative of the truncated two-point function in the amplitude at one
of its sites. -/
theorem hasDerivAt_covariance (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (s : ℝ) (hx : 0 < a x) (y : Site) :
    HasDerivAt (fun t => covariance β s (update a x t) x y)
      (β * ∑ k ∈ adjacent x, a k * covariance β s a k y - covariance β s a x y * force β s a x -
        magnet β s a x * response β s a x y) (a x) := by
  have h1 := hasDerivAt_correlation hβ ha s hx y
  have h2 := hasDerivAt_magnet hβ ha s hx x
  have h3 := hasDerivAt_magnet hβ ha s hx y
  have h4 := h1.fun_sub (h2.fun_mul h3)
  simp only [update_eq_self] at h4
  refine h4.congr_deriv ?_
  have h5 : ∑ k ∈ adjacent x, a k * covariance β s a k y =
      ∑ k ∈ adjacent x, a k * correlation β s a k y -
        (∑ k ∈ adjacent x, height β s a k) * magnet β s a y := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [covariance, height]; ring
  rw [h5, response_self, covariance]
  ring

/-- The derivative of the potential before the division by the mean sign. -/
theorem hasDerivAt_excess (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (hx : 0 < a x) (y : Site) :
    HasDerivAt (fun t => excess β s (update a x t) x y / t)
      (β * ∑ k ∈ adjacent x, excess β s a k y - excess β s a x y / a x * force β s a x +
        magnet β s a x * ((if x = y then magnet β s a x else 0) + a y * response β s a x y))
          (a x) := by
  have h1 := hasDerivAt_rise hβ hs ha hx y
  have h2 := hasDerivAt_covariance hβ ha s hx y
  have h3 : HasDerivAt (fun t => update a x t y) (if x = y then 1 else 0) (a x) := by
    by_cases h : y = x
    · subst h
      simpa using hasDerivAt_id' (a y)
    · simpa [h, Ne.symm h] using hasDerivAt_const (a x) (a y)
  have h4 := h1.fun_sub (h3.fun_mul h2)
  simp only [update_eq_self] at h4
  have h5 : (fun t => excess β s (update a x t) x y / t) =ᶠ[nhds (a x)] fun t =>
      kernel β s (update a x t) x y / t - update a x t y * covariance β s (update a x t) x y := by
    filter_upwards [lt_mem_nhds hx] with t ht
    rw [excess, update_self, sub_div]
    field_simp
  refine (h4.congr_of_eventuallyEq h5).congr_deriv ?_
  have h6 : ∑ k ∈ adjacent x, excess β s a k y = ∑ k ∈ adjacent x, kernel β s a k y -
      a y * ∑ k ∈ adjacent x, a k * covariance β s a k y := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [excess]; ring
  have h7 : excess β s a x y / a x = kernel β s a x y / a x - a y * covariance β s a x y := by
    rw [excess, sub_div]
    field_simp
  rw [h6, h7]
  by_cases h : x = y
  · subst h
    simp only [ite_true]
    have h8 : covariance β s a x x = 1 - magnet β s a x * magnet β s a x := by
      rw [covariance, correlation_self]
    rw [h8]
    ring
  · simp only [ite_eq_right h]
    ring

theorem amplitude_pos_of_magnet (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (hm : 0 < magnet β s a x) :
    0 < a x := by
  refine lt_of_le_of_ne (ha x) fun h => hm.ne' (magnet_zero hβ ha s h.symm)

/-- The equation of the potential. Every neighbour pulls with its conditional
mean, the homogeneous field absorbs, and the source is the derivative of the
weighted sum of the conditional means. -/
theorem hasDerivAt_potential (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x)
    (hm : 0 < magnet β s a x) (hR : R ≠ 0) (Q : Finset Site) (g : Site → ℝ) :
    HasDerivAt (fun t => potential β s (update a x t) R Q g x)
      (pull β s a Q g x / R ^ 2 - (s * potential β s a R Q g x + β * ∑ k ∈ adjacent x,
        height β s a k * (potential β s a R Q g x - potential β s a R Q g k)) / magnet β s a x)
          (a x) := by
  have hx := amplitude_pos_of_magnet hβ ha hm
  let P (t : ℝ) : ℝ := ∑ y ∈ Q, excess β s (update a x t) x y / t * g y
  have h1 : HasDerivAt P (β * ∑ k ∈ adjacent x, ∑ y ∈ Q, excess β s a k y * g y -
      (∑ y ∈ Q, excess β s a x y * g y) / a x * force β s a x +
        magnet β s a x * pull β s a Q g x) (a x) := by
    refine (HasDerivAt.fun_sum fun y _ => (hasDerivAt_excess hβ hs ha hx y).mul_const (g y)).congr_deriv ?_
    have e1 : β * ∑ k ∈ adjacent x, ∑ y ∈ Q, excess β s a k y * g y =
        ∑ y ∈ Q, β * (∑ k ∈ adjacent x, excess β s a k y) * g y := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_mul, mul_assoc]
    have e2 : (∑ y ∈ Q, excess β s a x y * g y) / a x * force β s a x =
        ∑ y ∈ Q, excess β s a x y / a x * force β s a x * g y := by
      rw [Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by ring
    have e3 : pull β s a Q g x = ∑ y ∈ Q, ((if x = y then magnet β s a x else 0) +
        a y * response β s a x y) * g y := by
      simp only [pull, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq]
      refine congrArg₂ (· + ·) (by split_ifs <;> ring) (Finset.sum_congr rfl fun y _ => by ring)
    rw [e1, e2, e3, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h2 := hasDerivAt_magnet hβ ha s hx x
  have hP : P (a x) = R ^ 2 * (magnet β s a x * potential β s a R Q g x) := by
    have h3 := height_mul_potential hβ hs ha hR Q g x
    have h4 : P (a x) = (∑ y ∈ Q, excess β s a x y * g y) / a x := by
      simp only [P, update_eq_self, Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [h4, ← h3, height]
    field_simp
  have h5 := (h1.div (h2.const_mul (R ^ 2)) (by
    simp only [update_eq_self]
    exact mul_ne_zero (pow_ne_zero 2 hR) hm.ne'))
  simp only [update_eq_self] at h5
  have h6 : (fun t => potential β s (update a x t) R Q g x) =ᶠ[nhds (a x)]
      (P / fun t => R ^ 2 * magnet β s (update a x t) x) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    simp only [P, Pi.div_apply, potential_eq, height, update_self]
    rw [Finset.sum_congr rfl fun y _ => (by ring : excess β s (update a x t) x y / t * g y =
      (excess β s (update a x t) x y * g y) / t), ← Finset.sum_div, div_div]
    congr 1
    ring
  refine (h5.congr_of_eventuallyEq h6).congr_deriv ?_
  have h7 (k : Site) : ∑ y ∈ Q, excess β s a k y * g y =
      R ^ 2 * (height β s a k * potential β s a R Q g k) := (height_mul_potential hβ hs ha hR Q g k).symm
  have h8 : (∑ y ∈ Q, excess β s a x y * g y) / a x =
      R ^ 2 * (magnet β s a x * potential β s a R Q g x) := by
    rw [h7, height]
    field_simp
  have h9 : ∑ k ∈ adjacent x, height β s a k * (potential β s a R Q g x - potential β s a R Q g k) =
      (∑ k ∈ adjacent x, height β s a k) * potential β s a R Q g x -
        ∑ k ∈ adjacent x, height β s a k * potential β s a R Q g k := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => mul_sub _ _ _
  rw [hP, h8, response_self, h9]
  simp only [h7, ← Finset.mul_sum]
  have hm' := hm.ne'
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
