module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Crop.Flat
import Mathlib.Tactic.Ring

/-! Conversion of inverse panel size and exponential remainders into scale powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Filter Residual Real
open Meet (PositiveScale)

variable {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}

def Wide (l : Filter ℕ) (y : ℕ → ℝ) (S : ℕ → ℕ) :=
  ∀ τ > (0:ℝ), ∀ᶠ s in l, y s ^ (-τ) ≤ (S s:ℝ)

theorem Wide.payment (hs : Wide l y S) (hy : PositiveScale l y) (C : ℝ)
    (j : ℕ) : ∀ᶠ s in l, C ≤ y s^j * (S s:ℝ) := by
  filter_upwards [hy.pos,hs (j+1) (by positivity),absorb_nat hy (Nat.lt_succ_self 0) C]
    with s hp hx hb
  rw [pow_zero,pow_one] at hb
  rw [rpow_neg hp.le,← Nat.cast_add_one,rpow_natCast] at hx
  have hh := (inv_le_iff_one_le_mul₀ (pow_pos hp _)).mp hx
  apply le_of_mul_le_mul_left _ hp
  rw [mul_comm _ C,← mul_assoc,← pow_succ']
  rw [mul_comm] at hh
  exact hb.trans hh

theorem Wide.large (hs : Wide l y S) (hy : PositiveScale l y) (R : ℕ) :
    ∀ᶠ s in l, R ≤ S s := by
  filter_upwards [hs.payment hy R 0] with s h
  simpa using h

theorem near_price {r D c : ℝ} {M : ℕ} (hc : 0 < c)
    (hr : 0 ≤ r) (hp : D/c ≤ r*M) :
    D*exp (-(c*M)) ≤ r := by
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  refine (div_le_iff₀ hc |>.mp hp).trans ?_
  rw [mul_assoc,mul_comm (M:ℝ)]
  exact mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) hr

theorem far_price {r C : ℝ} {M n t : ℕ} (hr : 0 ≤ r)
    (hp : 2*C*t ≤ r*M) (ht : 0 < t) (hn : M ≤ t*n) :
    2*C ≤ r*(1+(n:ℝ)) := by
  apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ) by exact_mod_cast ht)
  rw [mul_assoc r]
  refine hp.trans (mul_le_mul_of_nonneg_left ?_ hr)
  refine (Nat.cast_le.mpr hn).trans ?_
  rw [Nat.cast_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (by simp) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
