module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The weight of the third colour: the exponential of a truncated square. Halving
the argument loses a fourth power up to an exponentially small change of the
rotation, which is paid by the hyperbolic cosine of the rotated plane -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


/-- The exponential of a truncated square. -/
def bonus (δ x : ℝ) : ℝ := Real.exp (min (δ * x ^ 2) (1 / (16 * δ)))

/-- The relative loss of the angle in one doubling. -/
def loss (δ : ℝ) : ℝ := Real.exp (-(1 / (32 * δ)))

theorem loss_pos (δ : ℝ) : 0 < loss δ := Real.exp_pos _

theorem loss_lt_half {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1/32) : loss δ < 1/2 := by
  have h : (1:ℝ) ≤ 1 / (32 * δ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  calc
    loss δ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (neg_le_neg h)
    _ < 1/2 := by
      have := Real.exp_neg_one_lt_d9
      linarith

theorem bonus_pos (δ x : ℝ) : 0 < bonus δ x := Real.exp_pos _

theorem one_le_bonus {δ : ℝ} (h0 : 0 < δ) (x : ℝ) : 1 ≤ bonus δ x :=
  Real.one_le_exp (le_min (by positivity) (by positivity))

theorem bonus_zero {δ : ℝ} (h0 : 0 < δ) : bonus δ 0 = 1 := by
  rw [bonus, zero_pow two_ne_zero, mul_zero, min_eq_left (by positivity), Real.exp_zero]

theorem bonus_le {δ : ℝ} (h0 : 0 < δ) (x : ℝ) : bonus δ x ≤ Real.exp (|x| / 4) := by
  refine Real.exp_le_exp.mpr ?_
  by_contra hc
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (not_le.mp hc)
  have h3 : (|x| / 4) * (|x| / 4) < δ * x ^ 2 * (1 / (16 * δ)) :=
    mul_lt_mul'' h1 h2 (by positivity) (by positivity)
  rw [← sq_abs x] at h3
  have h4 : δ * |x| ^ 2 * (1 / (16 * δ)) = |x| / 4 * (|x| / 4) := by
    field_simp
    ring
  linarith

theorem sq_le_bonus {δ : ℝ} (h0 : 0 < δ) (x : ℝ) :
    1 + (δ * x ^ 2 - 4 * δ ^ 3 * x ^ 4) ≤ bonus δ x := by
  have h1 : δ * x ^ 2 - 4 * δ ^ 3 * x ^ 4 ≤ min (δ * x ^ 2) (1 / (16 * δ)) := by
    refine le_min (sub_le_self _ (by positivity)) ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (8 * δ ^ 2 * x ^ 2 - 1)]
  have h2 := Real.add_one_le_exp (min (δ * x ^ 2) (1 / (16 * δ)))
  rw [bonus]
  linarith

theorem abs_le_cosh (x : ℝ) : Real.exp |x| ≤ 2 * Real.cosh x := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have := Real.exp_pos (-|x|)
  linarith

/-- The weights of the two colours together, compared at a slightly smaller angle. -/
theorem bonus_double {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1/32) (x : ℝ) :
    Real.cosh ((1 - loss δ) * x) + 1/2 * bonus δ ((1 - loss δ) * x) ≤
      Real.cosh x + 1/2 * bonus δ (2 * x) ^ (1/4 : ℝ) := by
  have hl0 := loss_pos δ
  have hl1 := loss_lt_half h0 h1
  let y := (1 - loss δ) * x
  have hy : |y| = (1 - loss δ) * |x| := by
    rw [abs_mul, abs_of_pos (by linarith)]
  have hyx : |y| ≤ |x| := by
    rw [hy]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  have hq : bonus δ (2 * x) ^ (1/4 : ℝ) = Real.exp (min (4 * (δ * x ^ 2)) (1 / (16 * δ)) / 4) := by
    rw [bonus, ← Real.exp_mul]
    congr 1
    ring_nf
  rw [hq]
  change Real.cosh y + 1/2 * bonus δ y ≤ _
  by_cases hs : 4 * (δ * x ^ 2) ≤ 1 / (16 * δ)
  · rw [min_eq_left hs]
    refine add_le_add (Real.cosh_le_cosh.mpr hyx)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((min_le_left _ _).trans ?_)) (by norm_num))
    have h2 : y ^ 2 ≤ x ^ 2 := sq_le_sq.mpr hyx
    have h3 := mul_le_mul_of_nonneg_left h2 h0.le
    linarith
  · have hx : 1 / (8 * δ) < |x| := by
      by_contra hc
      have h2 : |x| ^ 2 ≤ (1 / (8 * δ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (not_lt.mp hc) 2
      rw [sq_abs] at h2
      refine hs ?_
      calc
        _ ≤ 4 * (δ * (1 / (8 * δ)) ^ 2) := by gcongr
        _ = _ := by
          field_simp
          ring
    have hx4 : 4 ≤ |x| := by
      refine le_trans ?_ hx.le
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hb : bonus δ y ≤ Real.exp (|x| / 4) :=
      (bonus_le h0 y).trans (Real.exp_le_exp.mpr (by linarith))
    have hloss : 1 ≤ loss δ * Real.exp (|x| / 4) := by
      rw [loss, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have : 1 / (32 * δ) = 1 / (8 * δ) / 4 := by
        field_simp
        norm_num
      linarith
    have hhalf : |x| / 2 ≤ |y| := by
      rw [hy]
      nlinarith [abs_nonneg x]
    have hc : Real.cosh y + loss δ * |x| * Real.sinh (|x| / 2) ≤ Real.cosh x := by
      have h2 : Real.cosh x = Real.cosh (|x| - |y|) * Real.cosh |y| +
          Real.sinh (|x| - |y|) * Real.sinh |y| := by
        rw [← Real.cosh_add, sub_add_cancel, Real.cosh_abs]
      have h3 : |x| - |y| = loss δ * |x| := by
        rw [hy]
        ring
      have h4 : 0 ≤ |x| - |y| := sub_nonneg.mpr hyx
      have h5 : |x| - |y| ≤ Real.sinh (|x| - |y|) := Real.self_le_sinh_iff.mpr h4
      have h6 : Real.sinh (|x| / 2) ≤ Real.sinh |y| := Real.sinh_le_sinh.mpr hhalf
      have h7 : 0 ≤ Real.sinh (|x| / 2) := Real.sinh_nonneg_iff.mpr (by positivity)
      have h8 := mul_le_mul h5 h6 h7 (h4.trans h5)
      have h9 := mul_le_mul_of_nonneg_right (Real.one_le_cosh (|x| - |y|)) (Real.cosh_pos |y|).le
      rw [h2, ← h3, ← Real.cosh_abs y]
      linarith
    have hs2 : Real.exp (|x| / 4) * Real.exp (|x| / 4) / 4 ≤ Real.sinh (|x| / 2) := by
      rw [← Real.exp_add, Real.sinh_eq, show |x| / 4 + |x| / 4 = |x| / 2 by ring]
      have h2 : Real.exp (-(|x| / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h3 := Real.add_one_le_exp (|x| / 2)
      linarith
    have hfin : 1/2 * Real.exp (|x| / 4) ≤ loss δ * |x| * Real.sinh (|x| / 2) := by
      have he := Real.exp_pos (|x| / 4)
      calc
        1/2 * Real.exp (|x| / 4) ≤ (loss δ * Real.exp (|x| / 4)) * (4 * (Real.exp (|x| / 4) / 4)) := by
          nlinarith
        _ ≤ (loss δ * Real.exp (|x| / 4)) * (|x| * (Real.exp (|x| / 4) / 4)) := by gcongr
        _ = loss δ * |x| * (Real.exp (|x| / 4) * Real.exp (|x| / 4) / 4) := by ring
        _ ≤ _ := by gcongr
    have hp : 0 ≤ 1/2 * Real.exp (min (4 * (δ * x ^ 2)) (1 / (16 * δ)) / 4) := by positivity
    linarith

/-- The weights of the two colours are at most twice the ordinary ones. -/
theorem bonus_le_two {δ : ℝ} (h0 : 0 < δ) (x : ℝ) :
    Real.cosh x + 1/2 * bonus δ x ≤ 2 * (Real.cosh x + 1/2) := by
  have h1 : bonus δ x ≤ Real.exp |x| :=
    (bonus_le h0 x).trans (Real.exp_le_exp.mpr (by linarith [abs_nonneg x]))
  linarith [abs_le_cosh x]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
