module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At a source of size at most one fourth of the inverse standard deviation,
a cubic differential inequality bounds the transverse second moment by a
fixed multiple of its initial scale. This is the local version of the
exponential estimate in `center/pair.md`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Column

open Set

private theorem derivative_bound {K D R : ℝ} (hK : 0 ≤ K) (hD : D^2 ≤ 3*K^3) (hR : 0 < R) :
    |-(D/(2*√(K+R^2)))/√(K+R^2)^2| ≤ 1 := by
  have hp : 0 < K + R^2 := by positivity
  have hs := Real.sqrt_pos.mpr hp
  rw [abs_div, abs_neg, abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)*√(K+R^2)),
    abs_of_pos (sq_pos_of_pos hs), div_le_iff₀ (sq_pos_of_pos hs),
    div_le_iff₀ (by positivity : 0 < (2:ℝ)*√(K+R^2)), one_mul]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hp.le]
  linarith only [hD, pow_nonneg hK 3,
    pow_le_pow_left₀ hK (le_add_of_nonneg_right (sq_nonneg R)) 3]

variable {K D : ℝ → ℝ} {t R : ℝ}

private theorem reciprocal_control (hR : 0 < R) (hk : ∀ s, 0 ≤ K s)
    (hd : ∀ s, HasDerivAt K (D s) s) (hu : ∀ s, D s ^ 2 ≤ 3*K s ^ 3) (t : ℝ) :
    (√(K 0 + R^2))⁻¹ - (√(K t + R^2))⁻¹ ≤ |t| := by
  let f (s : ℝ) := (√(K s + R^2))⁻¹
  let g (s : ℝ) := -(D s / (2*√(K s + R^2))) / √(K s + R^2)^2
  have hg (s : ℝ) (_ : s ∈ (univ : Set ℝ)) : HasDerivWithinAt f (g s) univ s := by
    have hp : 0 < K s + R^2 := add_pos_of_nonneg_of_pos (hk s) (sq_pos_of_pos hR)
    exact ((((hd s).add_const (R^2)).sqrt hp.ne').inv
      (Real.sqrt_pos.mpr hp).ne').hasDerivWithinAt
  have he (s : ℝ) (_ : s ∈ (univ : Set ℝ)) : ‖g s‖ ≤ 1 := derivative_bound (hk s) (hu s) hR
  have hl := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hg he (mem_univ t) (mem_univ 0)
  rw [one_mul, zero_sub, norm_neg] at hl
  exact (le_abs_self _).trans hl

theorem stability (hR : 0 < R) (hk : ∀ s, 0 ≤ K s)
    (hd : ∀ s, HasDerivAt K (D s) s) (hu : ∀ s, D s ^ 2 ≤ 3*K s ^ 3)
    (h₀ : K 0 ≤ 2*R^2) (ht : |t| ≤ 1/(4*R)) : K t ≤ 16*R^2 := by
  have hp (s : ℝ) : 0 < √(K s + R^2) :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (hk s) (sq_pos_of_pos hR))
  have h₁ : √(K 0 + R^2) ≤ 2*R := (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩
  have h₂ : √(K t + R^2) ≤ 4*R := by
    refine (inv_le_inv₀ (by positivity) (hp t)).mp ?_
    have he := reciprocal_control hR hk hd hu t
    have hh : (2*R)⁻¹ = (4*R)⁻¹ + 1/(4*R) := by field_simp; ring
    linarith only [he,ht,hh,inv_anti₀ (hp 0) h₁]
  have hh := pow_le_pow_left₀ (hp t).le h₂ 2
  rw [Real.sq_sqrt (add_nonneg (hk t) (sq_nonneg _))] at hh
  linarith only [hh,sq_nonneg R]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Column
end
