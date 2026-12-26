module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Quote.Definition

/-! Pointwise comparison with the homogeneous price. It includes the
zero denominator at a vanishing estimate and vanishing coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Quote

open MeasureTheory Finset Moderate Cost
open Chance (selected source)
open scoped ContDiff

variable {T : Type} [Fintype T] [DecidableEq T] {N : ℕ+} {a b c d : Fin N}
  {H : Space N T → ℝ} {h t κ : ℝ} {r : T → Bool}

def factor (κ : ℝ) := 8 * (1 + 1/κ)

theorem factor_pos (hκ : 0 < κ) : 0 < factor κ := by
  unfold factor
  positivity

variable {y z q B w : ℝ}

theorem J_cancel (ht : 0 < t) (hb : 0 ≤ B) (hy : 0 ≤ y) :
    (B + t*y) * Price.J t B y = y^2 := by
  rcases hy.eq_or_lt with rfl | hy
  · simp [Price.J]
  exact mul_div_cancel₀ _ (show B + t*y ≠ 0 by positivity)

theorem le_weighted (hκ : 0 < κ) (hw : 1 ≤ w) (hq : 0 ≤ q) :
    q ≤ (1 + 1/κ) * w * q := by
  apply le_mul_of_one_le_left hq
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) hw

theorem square_le (ht : 0 < t) (hκ : 0 < κ) (hb : 0 ≤ B) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hzy : z ≤ 2*y) (hw : 1 ≤ w) (hbq : B ≤ q)
    (htq : t*y ≤ (1 + 1/κ) * w * q) :
    z^2 ≤ factor κ * (w * Price.J t B y) * q := by
  have hd : B + t*y ≤ 2 * ((1 + 1/κ) * w * q) := by
    rw [two_mul]
    exact add_le_add (hbq.trans (le_weighted hκ hw (hb.trans hbq))) htq
  calc
    z^2 ≤ (2*y)^2 := pow_le_pow_left₀ hz hzy _
    _ = 4 * ((B + t*y) * Price.J t B y) := by rw [J_cancel ht hb hy]; ring
    _ ≤ 4 * ((2 * ((1 + 1/κ) * w * q)) * Price.J t B y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (Price.J_nonneg ht hb hy))
        (by norm_num)
    _ = _ := by unfold factor; ring

theorem diagonal_le (ht : 0 < t) (hκ : 0 < κ) (hb : 0 ≤ B) (hz : 0 ≤ z) (hzy : z ≤ y)
    (x : ℝ) (hbq : B ≤ q) (htq : κ * Real.exp (-4 * |x|) * t * y ≤ q) :
    (z + y)^2 ≤ factor κ * (Real.exp (2 * |x| + 2 * |x|) * Price.J t B y) * q := by
  have hy := hz.trans hzy
  rw [show 2 * |x| + 2 * |x| = 4 * |x| by ring]
  apply square_le ht hκ hb hy (add_nonneg hz hy) (by linarith only [hzy])
    (Real.one_le_exp (by positivity)) hbq
  calc
    t * y = 1/κ * Real.exp (4 * |x|) * (κ * Real.exp (-4 * |x|) * t * y) := by
      rw [neg_mul, Real.exp_neg]
      field_simp
    _ ≤ 1/κ * Real.exp (4 * |x|) * q :=
      mul_le_mul_of_nonneg_left htq (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le) (hb.trans hbq)

theorem pair_le (ht : 0 < t) (hκ : 0 < κ) (hb : 0 ≤ B) (hy : 0 ≤ y)
    (x x' : ℝ) (hbq : B ≤ q) (htq : t * y ≤ q) :
    y^2 ≤ factor κ * (Real.exp (2 * |x| + 2 * |x'|) * Price.J t B y) * q := by
  have hw : 1 ≤ Real.exp (2 * |x| + 2 * |x'|) := Real.one_le_exp (by positivity)
  exact square_le ht hκ hb hy hy (by linarith only [hy]) hw hbq
    (htq.trans (le_weighted hκ hw (hb.trans hbq)))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Quote
end
