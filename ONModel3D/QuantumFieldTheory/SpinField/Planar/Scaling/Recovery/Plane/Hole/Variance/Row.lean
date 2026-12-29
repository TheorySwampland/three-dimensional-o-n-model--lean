module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Variance.Definition
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a retained angle, the true conditional mean is controlled by a
conditional redraw. On entries below the likelihood cutoff the redraw
weight is bounded by the square-root weight. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Variance

open Finset
open scoped Real

variable {X Y : Type} [Fintype Y] {p q h : X → Y → ℝ}

private theorem redraw (hp : ∀ x y, 0 ≤ p x y) {x : X} (hs : 0 < mass p x) :
    (∑ y, p x y * (h x y - mean p h x)^2) ≤
      ∑ y, ∑ z, (h x y-h x z)^2 * (p x y * p x z / mass p x) := by
  refine sum_le_sum fun y _ => ?_
  let d (z : Y) := h x y - h x z
  have he : (∑ z, p x z * d z) = mass p x * (h x y - mean p h x) := by
    simp only [d, mul_sub, sum_sub_distrib, ← sum_mul, mean]
    change mass p x * h x y - (∑ z, p x z * h x z) = _
    congr 1
    field_simp
  have hu := sum_mul_sq_le_sq_mul_sq univ (fun z => √(p x z))
    (fun z => √(p x z) * d z)
  simp_rw [mul_pow, ← mul_assoc, ← sq, Real.sq_sqrt (hp x _)] at hu
  change (∑ z, p x z * d z)^2 ≤ mass p x * (∑ z, p x z * d z^2) at hu
  rw [he] at hu
  have hv : (h x y - mean p h x)^2 ≤ (∑ z, p x z * d z^2) / mass p x := by
    apply (le_div_iff₀ hs).mpr
    apply (mul_le_mul_iff_of_pos_left hs).mp
    convert hu using 1; ring
  refine (mul_le_mul_of_nonneg_left hv (hp x y)).trans_eq ?_
  rw [← mul_div_assoc, mul_sum, sum_div]
  exact sum_congr rfl (fun z _ => by dsimp only [d]; ring)

private theorem below (hp : ∀ x y, 0 ≤ p x y) (hq : ∀ x y, 0 ≤ q x y)
    (hac : ∀ x y, 0 < p x y → 0 < q x y) {x : X} (hs : 0 < mass p x)
    {L : ℝ} (hL : 0 ≤ L) {y : Y} (hy : likelihood p q x y ≤ L) :
    p x y ≤ √(L * mass p x) * √(p x y * q x y) := by
  rcases (hp x y).eq_or_lt with hn | hn
  · rw [← hn, zero_mul, Real.sqrt_zero, mul_zero]
  have hden := mul_pos hs (hac x y hn)
  have hu : p x y ≤ L * (mass p x * q x y) := (div_le_iff₀ hden).mp hy
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hL hs.le), Real.sq_sqrt (mul_nonneg (hp x y) (hq x y))]
  nlinarith only [mul_le_mul_of_nonneg_left hu (hp x y)]

private theorem pair_bound (hp : ∀ x y, 0 ≤ p x y) (hq : ∀ x y, 0 ≤ q x y)
    (hac : ∀ x y, 0 < p x y → 0 < q x y) (hh : ∀ x y, |h x y| ≤ 1)
    {x : X} (hs : 0 < mass p x) {L : ℝ} (hL : 0 ≤ L) (y z : Y) :
    (h x y-h x z)^2 * (p x y * p x z / mass p x) ≤
      L * ((h x y-h x z)^2 * √(p x y*q x y) * √(p x z*q x z)) +
        4 * (tailMass p q L x y * p x z / mass p x) +
        4 * (p x y * tailMass p q L x z / mass p x) := by
  have hd : (h x y-h x z)^2 ≤ 4 := by
    have he := (abs_sub (h x y) (h x z)).trans (add_le_add (hh x y) (hh x z))
    have hg := pow_le_pow_left₀ (abs_nonneg _) he 2
    simpa only [sq_abs,show (1:ℝ)+1 = 2 by norm_num,show (2:ℝ)^2 = 4 by norm_num] using hg
  have hb : 0 ≤ L * ((h x y-h x z)^2 * √(p x y*q x y) * √(p x z*q x z)) := by
    positivity
  have hy₀ := hp x y
  have hz₀ := hp x z
  have hy' : 0 ≤ tailMass p q L x y := by unfold tailMass; split <;> first | exact hp x y | exact le_rfl
  have hz' : 0 ≤ tailMass p q L x z := by unfold tailMass; split <;> first | exact hp x z | exact le_rfl
  by_cases hy : L < likelihood p q x y
  · rw [tailMass, ite_eq_left hy]
    exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans
      (by linarith only [hb,show 0 ≤ 4 * (p x y * tailMass p q L x z / mass p x) by positivity])
  by_cases hz : L < likelihood p q x z
  · rw [show tailMass p q L x z = p x z from ite_eq_left hz]
    exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans
      (by linarith only [hb,show 0 ≤ 4 * (tailMass p q L x y * p x z / mass p x) by positivity])
  have hv : p x y * p x z / mass p x ≤ L * √(p x y*q x y) * √(p x z*q x z) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul
      (below hp hq hac hs hL (le_of_not_gt hy))
      (below hp hq hac hs hL (le_of_not_gt hz)) (hp x z) (by positivity)) hs.le).trans_eq ?_
    calc
      _ = ((√(L*mass p x))^2 * (√(p x y*q x y) * √(p x z*q x z))) / mass p x := by ring
      _ = _ := by
        rw [Real.sq_sqrt (mul_nonneg hL hs.le)]
        field_simp
  calc
    _ ≤ L * ((h x y-h x z)^2 * √(p x y*q x y) * √(p x z*q x z)) :=
      (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans_eq (by ring)
    _ ≤ _ := (le_add_of_nonneg_right
      (show 0 ≤ 4 * (tailMass p q L x y * p x z / mass p x) by positivity)).trans
      (le_add_of_nonneg_right (by positivity))


theorem row_bound (hp : ∀ x y, 0 ≤ p x y) (hq : ∀ x y, 0 ≤ q x y)
    (hac : ∀ x y, 0 < p x y → 0 < q x y) (hh : ∀ x y, |h x y| ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (x : X) :
    (∑ y, p x y * (h x y-mean p h x)^2) ≤
      L*(∑ y,∑ z, (h x y-h x z)^2 * √(p x y*q x y) * √(p x z*q x z)) +
      8*(∑ y, tailMass p q L x y) := by
  rcases (mass_nonneg hp x).eq_or_lt with he | hs
  · have hz (y : Y) : p x y = 0 := le_antisymm ((le_mass hp x y).trans_eq he.symm) (hp x y)
    simp [tailMass, hz, likelihood, not_lt_of_ge hL]
  let t (y : Y) := tailMass p q L x y
  let s := mass p x
  let r (y z : Y) := (h x y-h x z)^2 * √(p x y*q x y) * √(p x z*q x z)
  have hy (y : Y) : (∑ z, t y * p x z / s) = t y := by
    rw [← sum_div, ← mul_sum]
    change t y * s / s = t y
    exact mul_div_cancel_right₀ _ hs.ne'
  have hz : (∑ y, ∑ z, p x y * t z / s) = ∑ y, t y := by
    rw [sum_comm]
    refine sum_congr rfl (fun z _ => ?_)
    simpa only [mul_comm (p x _) (t z)] using hy z
  have h := redraw (h := h) hp hs
  refine h.trans ((sum_le_sum fun y _ => sum_le_sum fun z _ => pair_bound hp hq hac hh hs hL y z).trans_eq ?_)
  change (∑ y,∑ z, (L * r y z + 4*(t y*p x z/s) + 4*(p x y*t z/s))) = _
  simp only [sum_add_distrib, ← mul_sum, hy, hz, r]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Variance
