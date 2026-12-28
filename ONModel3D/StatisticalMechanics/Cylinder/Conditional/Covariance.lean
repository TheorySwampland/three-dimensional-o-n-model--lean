module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Mean
import Mathlib.Tactic

/-! Algebra of the second and third sign cumulants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset
open FixedCenter.Large.Sign (flip unit)

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+}
    (H : (I → Spin N) → ℝ) (σ : I → Spin N)
    (X Y Z : (I → ℤˣ) → ℝ)


def cov := mean H σ (fun ε => X ε * Y ε) - mean H σ X * mean H σ Y

def third := cov H σ (fun ε => X ε * Y ε) Z -
  mean H σ X * cov H σ Y Z - mean H σ Y * cov H σ X Z

theorem cov_comm : cov H σ X Y = cov H σ Y X := by
  rw [cov, cov, mul_comm (mean H σ Y)]
  exact congrArg (· - _) (congrArg (mean H σ) (funext fun _ => mul_comm _ _))

theorem cov_const (a : ℝ) : cov H σ (fun _ => a) X = 0 := by
  rw [cov, mean_mul, mean_const, sub_self]

theorem cov_mul (a : ℝ) : cov H σ (fun ε => a * X ε) Y = a * cov H σ X Y := by
  simp only [cov, mul_assoc, mean_mul, mul_sub]

theorem cov_div (a : ℝ) : cov H σ (fun ε => X ε / a) Y = cov H σ X Y / a := by
  simp_rw [div_eq_inv_mul]
  exact cov_mul H σ X Y _

theorem cov_add : cov H σ (fun ε => X ε + Y ε) Z = cov H σ X Z + cov H σ Y Z := by
  simp only [cov, add_mul, mean_add]
  ring

theorem cov_sub : cov H σ (fun ε => X ε - Y ε) Z = cov H σ X Z - cov H σ Y Z := by
  simp only [cov, sub_mul, mean_sub]
  ring

theorem cov_sum {κ : Type*} (s : Finset κ) (f : κ → (I → ℤˣ) → ℝ) :
    cov H σ (fun ε => ∑ i ∈ s, f i ε) X = ∑ i ∈ s, cov H σ (f i) X := by
  simp only [cov, sum_mul, mean_sum, sum_sub_distrib]

theorem cov_abs {X Y : (I → ℤˣ) → ℝ} {a b : ℝ}
    (hX : ∀ ε, |X ε| ≤ a) (hY : ∀ ε, |Y ε| ≤ b) : |cov H σ X Y| ≤ 2 * (a * b) := by
  have ha := (abs_nonneg _).trans (hX 1)
  rw [cov, two_mul]
  refine (abs_sub _ _).trans (add_le_add (mean_abs H σ ?_) ?_)
  · intro ε
    rw [abs_mul]
    exact mul_le_mul (hX ε) (hY ε) (abs_nonneg _) ha
  · rw [abs_mul]
    exact mul_le_mul (mean_abs H σ hX) (mean_abs H σ hY) (abs_nonneg _) ha

theorem corr_abs (i j : I) : |corr H σ i j| ≤ 2 := by
  simpa only [one_mul, mul_one, cov, corr] using cov_abs H σ (X := bit i) (Y := bit j)
    (fun ε => (bit_abs i ε).le) (fun ε => (bit_abs j ε).le)

theorem corr_comm (i j : I) : corr H σ i j = corr H σ j i := cov_comm H σ _ _

theorem continuous_cov {H : (I → Spin N) → ℝ}
    {X Y : (I → Spin N) → (I → ℤˣ) → ℝ}
    (hH : Continuous H) (hX : ∀ ε, Continuous fun σ => X σ ε)
    (hY : ∀ ε, Continuous fun σ => Y σ ε) :
    Continuous fun σ => cov H σ (X σ) (Y σ) :=
  (continuous_mean (G := fun σ ε => X σ ε * Y σ ε) hH fun ε => (hX ε).mul (hY ε)).sub
    ((continuous_mean hH hX).mul (continuous_mean hH hY))

theorem continuous_corr {H : (I → Spin N) → ℝ} (hH : Continuous H) (i j : I) :
    Continuous fun σ => corr H σ i j :=
  continuous_cov (X := fun _ => bit i) (Y := fun _ => bit j) hH
    (fun _ => continuous_const) (fun _ => continuous_const)

theorem third_comm : third H σ X Y Z = third H σ X Z Y := by
  have he : (fun ε => X ε * Y ε * Z ε) = fun ε => X ε * Z ε * Y ε :=
    funext fun _ => mul_right_comm _ _ _
  rw [third, third, cov_comm H σ Z Y]
  simp only [cov, he]
  ring

theorem third_swap : third H σ X Y Z = third H σ Y X Z := by
  rw [third, third, show (fun ε => X ε * Y ε) = fun ε => Y ε * X ε from
    funext fun _ => mul_comm _ _]
  ring

theorem third_const (a : ℝ) : third H σ (fun _ => a) X Y = 0 := by
  rw [third, cov_mul, mean_const, cov_const, mul_zero, sub_self, sub_zero]

theorem third_add (W : (I → ℤˣ) → ℝ) :
    third H σ (fun ε => X ε + Y ε) Z W = third H σ X Z W + third H σ Y Z W := by
  simp only [third, add_mul, mean_add, cov_add]
  ring

theorem third_div (a : ℝ) :
    third H σ (fun ε => X ε / a) Y Z = third H σ X Y Z / a := by
  simp only [third, div_mul_eq_mul_div, ← mul_div_assoc, cov_div, mean_div, sub_div]

theorem third_sum {κ : Type*} (s : Finset κ) (f : κ → (I → ℤˣ) → ℝ) :
    third H σ (fun ε => ∑ i ∈ s, f i ε) X Y = ∑ i ∈ s, third H σ (f i) X Y := by
  simp only [third, sum_mul, mean_sum, cov_sum, sum_sub_distrib, mul_sum]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
