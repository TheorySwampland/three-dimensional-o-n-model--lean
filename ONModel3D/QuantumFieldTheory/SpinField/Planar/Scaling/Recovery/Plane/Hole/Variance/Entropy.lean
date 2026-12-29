module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Variance.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! An upper likelihood tail bound for the true measure. Zero entries
of the true measure can carry positive reference mass. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Variance

open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] {p q : X → Y → ℝ}

private theorem log_term_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a → 0 < b) : a-b ≤ a * Real.log (a/b) := by
  rcases ha.eq_or_lt with he | he
  · rw [← he,zero_sub,zero_mul]
    exact neg_nonpos.mpr hb
  have hr := hab he
  have ht := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (div_pos he hr)) ha
  refine le_trans (le_of_eq ?_) ht
  field_simp

omit [Fintype X] in
private theorem term_lower (hp : ∀ x y, 0 ≤ p x y) (hq : ∀ x y, 0 ≤ q x y)
    (hac : ∀ x y, 0 < p x y → 0 < q x y) (x : X) (y : Y) :
    p x y - mass p x * q x y ≤ p x y * Real.log (likelihood p q x y) :=
  log_term_lower (hp x y) (mul_nonneg (mass_nonneg hp x) (hq x y))
    (fun h => mul_pos (h.trans_le (le_mass hp x y)) (hac x y h))

private theorem reference_mass (hmass : (∑ x, mass p x) = 1)
    (hqmass : ∀ x, (∑ y, q x y) = 1) : (∑ x, ∑ y, mass p x * q x y) = 1 := by
  simp_rw [← mul_sum, hqmass, mul_one]
  exact hmass

theorem entropy_nonneg (hp : ∀ x y, 0 ≤ p x y) (hmass : (∑ x, mass p x) = 1)
    (hq : ∀ x y, 0 ≤ q x y) (hqmass : ∀ x, (∑ y, q x y) = 1)
    (hac : ∀ x y, 0 < p x y → 0 < q x y) : 0 ≤ entropy p q := by
  have hi : (∑ x, ∑ y, (p x y - mass p x * q x y)) ≤ entropy p q :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => term_lower hp hq hac x y
  simp_rw [sum_sub_distrib] at hi
  rw [show (∑ x, ∑ y, p x y) = 1 from hmass, reference_mass hmass hqmass, sub_self] at hi
  exact hi

theorem tail_bound (hp : ∀ x y, 0 ≤ p x y) (hmass : (∑ x, mass p x) = 1)
    (hq : ∀ x y, 0 ≤ q x y) (hqmass : ∀ x, (∑ y, q x y) = 1)
    (hac : ∀ x y, 0 < p x y → 0 < q x y) {C L : ℝ}
    (hKL : entropy p q ≤ C) (hL : 1 < L) :
    (∑ x, ∑ y, tailMass p q L x y) ≤ (C+1)/Real.log L := by
  have hL' : 0 < L := zero_lt_one.trans hL
  have hlog := Real.log_pos hL
  apply (le_div_iff₀ hlog).mpr
  simp_rw [sum_mul]
  calc
    _ ≤ ∑ x, ∑ y, (p x y * Real.log (likelihood p q x y) + mass p x * q x y) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      by_cases h : L < likelihood p q x y
      · rw [tailMass, ite_eq_left h]
        exact (mul_le_mul_of_nonneg_left (Real.log_le_log hL' h.le) (hp x y)).trans
          (le_add_of_nonneg_right (mul_nonneg (mass_nonneg hp x) (hq x y)))
      · rw [tailMass, ite_eq_right h, zero_mul]
        linarith only [term_lower hp hq hac x y, hp x y]
    _ = entropy p q + 1 := by
      simp_rw [sum_add_distrib]
      rw [reference_mass hmass hqmass]
      rfl
    _ ≤ C+1 := add_le_add hKL le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Variance
