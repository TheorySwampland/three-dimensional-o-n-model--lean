module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure.Support

/-! A finite-difference bound along the fixed-product curve. The change in
field contributes a nonnegative sum to the two pressure increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure

open Moderate
open Moderate.Pressure (outer)

variable {N : ℕ+} {β : ℝ} {a b c : Fin N} {k : ℕ} {u s h : ℝ}

private theorem field_pair {g x y : ℝ} (hg : 0 < g) (hx : 0 ≤ x)
    (e : h * x = g * y) : 0 ≤ (g - h) * x + (h - g) * y := by
  apply nonneg_of_mul_nonneg_left _ hg
  convert mul_nonneg (sq_nonneg (g - h)) hx using 1
  linear_combination (g - h) * e

variable {t g : ℝ}

/-- Two supporting planes along the curve, followed by one at the original
field. Choosing the third position equal to the first gives monotonicity. -/
theorem three_point (hN : 8 ≤ N.val) (hab : a ≠ b) (hc : c ∈ outer a b)
    (hg : 0 < g) (hm : 0 ≤ level β a b k s h)
    (e : h * level β a b k s h = g * level β a b k t g) (z : ℝ) :
    (z - t) * (excess β a b c k t g - excess β a b c k s h) ≤
      (z - s) * (excess β a b c k z h - excess β a b c k s h) := by
  have h1 := support (β := β) (k := k) hab hc s h t g
  have h2 := support (β := β) (k := k) hab hc t g z h
  have h3 := support (β := β) (k := k) hab hc z h s h
  have h4 := field_pair hg hm e
  apply le_of_mul_le_mul_left _ (ratio_pos hN)
  linarith only [h1, h2, h3, h4]

theorem increment (hN : 8 ≤ N.val) (hab : a ≠ b) (hc : c ∈ outer a b)
    (hg : 0 < g) (hm : 0 ≤ level β a b k s h)
    (e : h * level β a b k s h = g * level β a b k t g) :
    (t - s) * (excess β a b c k t g - excess β a b c k s h) ∈
      Set.Icc 0 (2 * (t - s) * (excess β a b c k (2 * t - s) h - excess β a b c k s h)) := by
  constructor
  · linarith only [three_point hN hab hc hg hm e s]
  · linarith only [three_point hN hab hc hg hm e (2 * t - s)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure
end
