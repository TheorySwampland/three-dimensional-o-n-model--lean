module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair.Comparison
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.Sphere
import Mathlib.Tactic

/-! A positive diagonal reading and a uniform lower bound for a
pair of squared coordinates on the unit sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair

open MeasureTheory Function Stiffness.Predict LeeYang Large
open scoped InnerProductSpace

open Moderate.Site (integral_sq integral_parts sphere_integrable)

variable {N : ℕ+} {b d : Fin N}

theorem sphere_mixed (hbd : b ≠ d) :
    1 / (3 * ((N : ℕ) : ℝ) ^ 2) ≤ ∫ t, (t.val b) ^ 2 * (t.val d) ^ 2 ∂sphereLaw N := by
  have he := integral_parts hbd (ψ := fun x => x ^ 3) (ψ' := fun x => 3 * x ^ 2)
    (fun x => by simpa using hasDerivAt_pow (𝕜 := ℝ) 3 x) (by fun_prop)
  have ha (x y : ℝ) : x ^ 2 * (3 * y ^ 2) = 3 * (x ^ 2 * y ^ 2) := by ring
  simp only [ha, integral_const_mul] at he
  let a : ℝ := 1 / (N : ℕ)
  have hi : Integrable (fun t : Spin N => t.val d ^ 2) (sphereLaw N) :=
    sphere_integrable (by fun_prop)
  have hl : (∫ t, (2 * a) * t.val d ^ 2 - a ^ 2 ∂sphereLaw N) ≤
      ∫ t, t.val d * t.val d ^ 3 ∂sphereLaw N := by
    refine integral_mono ((hi.const_mul _).sub (integrable_const _))
      (sphere_integrable (by fun_prop)) fun t => ?_
    dsimp only
    nlinarith only [sq_nonneg (t.val d ^ 2 - a)]
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul, integral_sq,
    integral_const, probReal_univ, one_smul, ← he] at hl
  have hq : 1 / (3 * ((N : ℕ) : ℝ) ^ 2) = a ^ 2 / 3 := by
    unfold a
    rw [div_pow, one_pow, div_div, mul_comm]
  rw [hq]
  change 2 * a * a - a ^ 2 ≤ _ at hl
  linarith only [hl]

variable {V : Type} [Fintype V] {g : (V → SpinSpace N) → ℝ}

omit [Fintype V] in
theorem joined_one (σ : V → Spin N) :
    joined (1, σ) = fun i => (σ i).val := by
  funext i
  simp [joined]

theorem square_pos (J : V → V → ℝ) (h : V → SpinSpace N) (hc : Continuous g) (hg : ∀ y, 0 < g y)
    (b : Fin N) (i : V) :
    0 < shell J h (fun y => (y i b) ^ 2 * g y) 1 := by
  have hw : 0 < ∫ σ, (σ i).val b ^ 2 ∂prior V N := by
    have hc' : Continuous fun t : Spin N => t.val b ^ 2 := by fun_prop
    refine lt_of_lt_of_eq ?_ (integral_comp_eval (μ := fun _ : V => sphereLaw N) (i := i)
      hc'.aestronglyMeasurable).symm
    rw [integral_sq]
    positivity
  have hc' : Continuous fun σ : V → Spin N => (σ i).val b ^ 2 := by fun_prop
  have hpos := (integral_pos_iff_support_of_nonneg (fun σ => sq_nonneg _)
    (Sign.integrable_of_continuous hc')).mp hw
  have hf : Continuous fun y : V → SpinSpace N => (y i b) ^ 2 * g y := by fun_prop
  rw [shell, radius_one, one_mul, total, integral_pos_iff_support_of_nonneg
    (fun σ => mul_nonneg (mul_nonneg (sq_nonneg _) (hg _).le) (Real.exp_pos _).le)
    (integrable_total hf 1)]
  refine hpos.trans_le (measure_mono fun σ hσ => ?_)
  rw [mem_support] at hσ ⊢
  simp only [joined_one]
  exact mul_ne_zero (mul_ne_zero hσ (hg _).ne') (Real.exp_pos _).ne'

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair
end
