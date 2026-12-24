module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The marked potential of a nonnegative source lies between zero and the
weighted sum of the conditional means. It is linear in the source, and at the
scale R it is at most a multiple of R, continuity/scalar-variance/potential.md
(1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Directional (adjacent)

variable {β s R : ℝ} {a : Site → ℝ} {Q : Finset Site} {f g : Site → ℝ} {x y : Site}

/-- The kernel without the conditional covariance of the signs. -/
def excess (β s : ℝ) (a : Site → ℝ) (x y : Site) : ℝ :=
  kernel β s a x y - a x * a y * covariance β s a x y

theorem excess_nonneg (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (x y : Site) :
    0 ≤ excess β s a x y := sub_nonneg.mpr (mul_covariance_le_kernel hβ hs ha x y)

theorem excess_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (x y : Site) :
    excess β s a x y ≤ height β s a x * height β s a y := kernel_sub_mul_covariance_le hβ hs ha x y

theorem excess_symm (β s : ℝ) (a : Site → ℝ) (x y : Site) :
    excess β s a x y = excess β s a y x := by
  rw [excess, excess, kernel_symm, covariance_comm, mul_comm (a x)]

theorem potential_eq (β s : ℝ) (a : Site → ℝ) (R : ℝ) (Q : Finset Site) (g : Site → ℝ) (x : Site) :
    potential β s a R Q g x = (∑ y ∈ Q, excess β s a x y * g y) / (R ^ 2 * height β s a x) := rfl

/-- The product of the potential and the height, also where the height vanishes. -/
theorem height_mul_potential (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (hR : R ≠ 0)
    (Q : Finset Site) (g : Site → ℝ) (x : Site) :
    R ^ 2 * (height β s a x * potential β s a R Q g x) = ∑ y ∈ Q, excess β s a x y * g y := by
  by_cases h : height β s a x = 0
  · rw [h, zero_mul, mul_zero]
    refine (Finset.sum_eq_zero fun y _ => ?_).symm
    have h1 := excess_le hβ hs ha x y
    rw [h, zero_mul] at h1
    rw [le_antisymm h1 (excess_nonneg hβ hs ha x y), zero_mul]
  · rw [potential_eq]
    field_simp

theorem potential_nonneg (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (hg : ∀ y ∈ Q, 0 ≤ g y)
    (R : ℝ) (x : Site) : 0 ≤ potential β s a R Q g x :=
  div_nonneg (Finset.sum_nonneg fun y hy => mul_nonneg (excess_nonneg hβ hs ha x y) (hg y hy))
    (mul_nonneg (sq_nonneg _) (height_nonneg hβ hs ha x))

/-- The potential is at most the weighted sum of the conditional means. -/
theorem potential_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (hg : ∀ y ∈ Q, 0 ≤ g y)
    (R : ℝ) (x : Site) :
    potential β s a R Q g x ≤ (∑ y ∈ Q, height β s a y * g y) / R ^ 2 := by
  have h0 : 0 ≤ (∑ y ∈ Q, height β s a y * g y) / R ^ 2 := div_nonneg (Finset.sum_nonneg fun y hy =>
    mul_nonneg (height_nonneg hβ hs ha y) (hg y hy)) (sq_nonneg _)
  rcases (height_nonneg hβ hs ha x).eq_or_lt with h | h
  · rw [potential_eq, ← h, mul_zero, div_zero]
    exact h0
  · have h1 : ∑ y ∈ Q, excess β s a x y * g y ≤ height β s a x * ∑ y ∈ Q, height β s a y * g y := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (excess_le hβ hs ha x y) (hg y hy)
    rw [potential_eq, mul_comm (R ^ 2), ← div_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    rwa [div_le_iff₀ h, mul_comm]

theorem potential_add (β s : ℝ) (a : Site → ℝ) (R : ℝ) (Q : Finset Site) (f g : Site → ℝ)
    (x : Site) : potential β s a R Q (fun y => f y + g y) x =
      potential β s a R Q f x + potential β s a R Q g x := by
  simp only [potential_eq, mul_add, Finset.sum_add_distrib, add_div]

theorem potential_const_mul (β s : ℝ) (a : Site → ℝ) (R : ℝ) (Q : Finset Site) (c : ℝ)
    (g : Site → ℝ) (x : Site) :
    potential β s a R Q (fun y => c * g y) x = c * potential β s a R Q g x := by
  simp only [potential_eq, mul_left_comm _ c, ← Finset.mul_sum, mul_div_assoc]

theorem potential_mono (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (h : ∀ y ∈ Q, f y ≤ g y)
    (R : ℝ) (x : Site) : potential β s a R Q f x ≤ potential β s a R Q g x :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun y hy =>
    mul_le_mul_of_nonneg_left (h y hy) (excess_nonneg hβ hs ha x y))
      (mul_nonneg (sq_nonneg _) (height_nonneg hβ hs ha x))

theorem abs_potential_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (hg : ∀ y ∈ Q, |g y| ≤ f y)
    (R : ℝ) (x : Site) : |potential β s a R Q g x| ≤ potential β s a R Q f x := by
  have h1 := potential_mono hβ hs ha (fun y hy => (abs_le.mp (hg y hy)).2) R x
  have h2 : potential β s a R Q (fun y => -1 * f y) x ≤ potential β s a R Q g x :=
    potential_mono hβ hs ha (fun y hy => (neg_one_mul (f y)).trans_le (abs_le.mp (hg y hy)).1) R x
  rw [potential_const_mul, neg_one_mul] at h2
  exact abs_le.mpr ⟨h2, h1⟩

/-- A source bounded by one has a potential bounded by its number of sites. -/
theorem abs_potential_le_card (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, a x ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ y ∈ Q, |g y| ≤ 1) (R : ℝ) (x : Site) :
    |potential β s a R Q g x| ≤ Q.card / R ^ 2 := by
  have h0 := fun x => (ha x).1
  refine (abs_potential_le hβ hs h0 (f := fun _ => 1) hg R x).trans
    ((potential_le hβ hs h0 (fun _ _ => zero_le_one) R x).trans
      (div_le_div_of_nonneg_right ?_ (sq_nonneg _)))
  refine (Finset.sum_le_card_nsmul _ _ 1 fun y _ => ?_).trans_eq (by rw [nsmul_eq_mul, mul_one])
  rw [mul_one]
  exact (height_le h0 y).trans (ha y).2

/-- The potential of a source on a box of the scale R is at most a multiple of R. -/
theorem abs_potential_le_scale (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, a x ∈ Set.Icc (0:ℝ) 1)
    {L n : ℕ} (hL : 1 ≤ L) (hn : 1 ≤ n) (hQ : Q ⊆ box (L * n)) (hg : ∀ y ∈ Q, |g y| ≤ 1) (x : Site) :
    |potential β s a n Q g x| ≤ 27 * (L:ℝ) ^ 3 * n := by
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  refine (abs_potential_le_card hβ hs ha hg n x).trans ?_
  rw [div_le_iff₀ (pow_pos hn0 2)]
  have h1 : (Q.card : ℝ) ≤ (2 * (L * n) + 1 : ℕ) ^ 3 := by
    have h2 : (box (L * n)).card = (2 * (L * n) + 1) ^ 3 := by
      rw [box, Fintype.card_piFinset]
      simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      omega
    exact_mod_cast (Finset.card_le_card hQ).trans_eq h2
  have h3 : ((2 * (L * n) + 1 : ℕ) : ℝ) ≤ 3 * (L * n) := by
    have : 1 ≤ L * n := Nat.mul_pos hL hn
    have h4 : 2 * (L * n) + 1 ≤ 3 * (L * n) := by omega
    exact_mod_cast h4
  refine (h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h3 3)).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
