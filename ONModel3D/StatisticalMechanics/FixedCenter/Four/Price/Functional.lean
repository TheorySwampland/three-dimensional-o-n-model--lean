module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Price.Definition
import Mathlib.Tactic

/-! Supporting linear forms, the one-sided Lipschitz bound and the likelihood
comparison for the homogeneous cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price

open Filter
open scoped Topology

variable {t b y z w : ℝ}

theorem support_le (ht : 0 < t) (hb : 0 ≤ b) (hy : 0 ≤ y) (w : ℝ) :
    2*w*y - w^2*(b+t*y) ≤ J t b y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp only [J, mul_zero, add_zero, zero_pow two_ne_zero, zero_div]
    exact sub_le_self _ (by positivity)
  rw [J, le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (y-w*(b+t*y))]

theorem support_eq (t b y : ℝ) :
    J t b y = 2*(y/(b+t*y))*y - (y/(b+t*y))^2*(b+t*y) := by
  by_cases he : b+t*y = 0
  · simp [J, he]
  unfold J
  field_simp
  ring

theorem J_excess (ht : 0 < t) (hb : 0 ≤ b) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    J t b y ≤ J t b z + max (y-z) 0 / t := by
  let w := y/(b+t*y)
  have hw : 0 ≤ w := by unfold w; positivity
  have hwt : t*w ≤ 1 := by
    rcases hy.eq_or_lt with h | h
    · simp [w, ← h]
    unfold w
    rw [← mul_div_assoc, div_le_one (by positivity)]
    exact le_add_of_nonneg_left hb
  have hp : 0 ≤ 2*w - w^2*t := by
    linarith only [mul_le_mul_of_nonneg_right hwt hw,hw]
  have h₁ : (2*w - w^2*t)*(y-z) ≤ max (y-z) 0/t := by
    rw [le_div_iff₀ ht]
    calc
      _ = ((2*w-w^2*t)*t)*(y-z) := by ring
      _ ≤ ((2*w-w^2*t)*t)*max (y-z) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg hp ht.le)
      _ ≤ _ := mul_le_of_le_one_left (le_max_right _ _) (by nlinarith only [sq_nonneg (1-t*w)])
  rw [support_eq t b y]
  change 2*w*y - w^2*(b+t*y) ≤ _
  linarith only [support_le ht hb hz w,h₁]

theorem J_compare {a q b' y' : ℝ} (ht : 0 < t) (ha : 0 < a) (hq : 1 ≤ q)
    (hb : 0 ≤ b) (hy : 0 ≤ y) (hb' : 0 ≤ b') (hy' : 0 ≤ y')
    (hl : a*b ≤ q*b') (hu : y' ≤ a*q*y) :
    J t b' y' ≤ q^3*a*J t b y := by
  have hq' := zero_lt_one.trans_le hq
  have hm := J_excess ht hb' hy' (show 0 ≤ a*q*y by positivity)
  rw [max_eq_right (sub_nonpos.mpr hu), zero_div, add_zero] at hm
  refine hm.trans ?_
  rcases hy.eq_or_lt with rfl | hy
  · simp [J]
  have he : a/q*(b+t*y) ≤ b'+t*(a*q*y) := by
    field_simp
    linarith only [hl,mul_le_mul_of_nonneg_right (one_le_pow₀ hq (n := 2))
      (show 0 ≤ a*t*y by positivity)]
  unfold J
  refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) he).trans_eq ?_
  field_simp

theorem integrand_nonneg {T Ω : Type} [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω}
    {S : Finset T} {Y : Ω → T → ℝ} {B F : Ω → ℝ}
    (ht : 0 < t) (hB : ∀ σ, 0 ≤ B σ) (hF : ∀ x, 0 ≤ mix S ν Y F x)
    (i j : S) (x : S → ℝ) : 0 ≤ integrand S ν Y t B F i j x :=
  mul_nonneg (Real.exp_pos _).le (J_nonneg ht (mix_nonneg _ _ _ hB x) (hF x))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price
end
