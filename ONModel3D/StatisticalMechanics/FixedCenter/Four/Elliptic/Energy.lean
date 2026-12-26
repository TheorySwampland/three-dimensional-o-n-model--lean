module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Approximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Testing a divergence-free flux against the square cutoff times
the regularization. Two squares control the error with the reciprocal
conductance on the fixed support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic

open MeasureTheory

variable {ι : Type} [Fintype ι] {A q : ι → (ι → ℝ) → ℝ} {a u χ : (ι → ℝ) → ℝ}

omit [Fintype ι] in
theorem compact_sq (hk : HasCompactSupport χ) : HasCompactSupport (fun x => χ x ^ 2) :=
  hk.comp_left (g := fun t => t^2) (by simp)

omit [Fintype ι] in
theorem compact_div (hk : HasCompactSupport χ) (a : (ι → ℝ) → ℝ) :
    HasCompactSupport (fun x => χ x ^ 2 / a x) := by
  simp only [div_eq_mul_inv]
  exact (compact_sq hk).mul_right

variable [DecidableEq ι]

theorem flux_test (hq : ∀ i, ContDiff ℝ 1 (q i)) (hz : ∀ x, ∑ i, D i (q i) x = 0)
    (hu : ContDiff ℝ 1 u) (hk : HasCompactSupport u) :
    ∑ i, ∫ x, q i x * D i u x = 0 := by
  have hi (i) : Integrable (fun x => D i (q i) x * u x) :=
    ((continuous_D (hq i) i).mul hu.continuous).integrable_of_hasCompactSupport hk.mul_left
  simp only [fun i => ibp (hq i) hu hk i, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  simp only [← Finset.sum_mul, hz, zero_mul, integral_zero, neg_zero]

private theorem energy_point {a : ℝ} (ha : 0 < a) (v w t s q : ℝ) :
    a * (w*t+v*s)^2 ≤
      2*(q * ((w*t+v*s)*t+v*t*s)) + 3*(a*s^2*v^2) + 2*(t^2/a*(q-a*w)^2) := by
  apply le_of_mul_le_mul_left _ ha
  have he : a * (2*(t^2/a*(q-a*w)^2)) = 2*t^2*(q-a*w)^2 := by
    field_simp
  rw [mul_add,he]
  linarith only [sq_nonneg (a*(w*t+v*s)+t*(q-a*w)), sq_nonneg (a*v*s+t*(q-a*w))]

theorem coordinate_energy (ha : ∀ i, ContDiff ℝ 1 (A i)) (hp : ∀ i x, 0 < A i x)
    (hq : ∀ i, ContDiff ℝ 1 (q i)) (hu : ContDiff ℝ 1 u) (hχ : ContDiff ℝ 1 χ)
    (hk : HasCompactSupport χ) (i : ι) :
    ∫ x, A i x * (D i (fun y => u y * χ y) x)^2 ≤
      2 * (∫ x, q i x * D i (fun y => u y * χ y * χ y) x) +
      3 * (∫ x, A i x * (D i χ x)^2 * u x^2) +
      2 * (∫ x, χ x^2 / A i x * (q i x - A i x * D i u x)^2) := by
  have h1 : Integrable (fun x => A i x * (D i (fun y => u y * χ y) x)^2) :=
    ((ha i).continuous.mul ((continuous_D (hu.mul hχ) i).pow 2)).integrable_of_hasCompactSupport
      (compact_sq (compact_D hk.mul_left i)).mul_left
  have h2 : Integrable (fun x => q i x * D i (fun y => u y * χ y * χ y) x) :=
    ((hq i).continuous.mul (continuous_D ((hu.mul hχ).mul hχ) i)).integrable_of_hasCompactSupport
      (compact_D hk.mul_left i).mul_left
  have h3 : Integrable (fun x => A i x * (D i χ x)^2 * u x^2) :=
    (localSq_of_continuous hu.continuous).integrable_weight
      ((ha i).continuous.mul ((continuous_D hχ i).pow 2)) (compact_sq (compact_D hk i)).mul_left
  have h4 : Integrable (fun x => χ x^2 / A i x * (q i x - A i x * D i u x)^2) :=
    (localSq_of_continuous ((hq i).continuous.sub
      ((ha i).continuous.mul (continuous_D hu i)))).integrable_weight
      ((hχ.continuous.pow 2).div (ha i).continuous fun x => (hp i x).ne') (compact_div hk _)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h2.const_mul 2) (h3.const_mul 3),
    ← integral_add ((h2.const_mul 2).fun_add (h3.const_mul 3)) (h4.const_mul 2)]
  refine integral_mono h1
    (((h2.const_mul 2).fun_add (h3.const_mul 3)).fun_add (h4.const_mul 2)) fun x => ?_
  dsimp only
  rw [D_mul ((hu.mul hχ).differentiable one_ne_zero) (hχ.differentiable one_ne_zero),
    D_mul (hu.differentiable one_ne_zero) (hχ.differentiable one_ne_zero)]
  exact energy_point (hp i x) _ _ _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic
end
