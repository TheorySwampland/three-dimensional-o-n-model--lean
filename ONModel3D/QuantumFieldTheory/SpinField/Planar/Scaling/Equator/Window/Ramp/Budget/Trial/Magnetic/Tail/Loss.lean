module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Tail.Joint
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The expected cost of all nonempty cutoff subsets -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Signs.Tail

def penalty (j : Tag) (q : ℕ) (σ : Channel.Field) : ℝ := (4 * radius j σ) ^ q

theorem penalty_nonneg (j : Tag) (q : ℕ) (σ : Channel.Field) : 0 ≤ penalty j q σ :=
  pow_nonneg (mul_nonneg (by norm_num) (radius_nonneg ..)) _

def loss (A : Finset Tag) (q : ℕ) (σ : Channel.Field) : ℝ :=
  (∏ j ∈ A, (1 + penalty j q σ)) - 1

theorem loss_nonneg (A : Finset Tag) (q : ℕ) (σ : Channel.Field) : 0 ≤ loss A q σ :=
  sub_nonneg.mpr (one_le_prod₀ fun _ _ => le_add_of_nonneg_right (penalty_nonneg ..))

theorem continuous_loss (A : Finset Tag) (q : ℕ) : Continuous (loss A q) :=
  (continuous_finsetProd A fun j _ => continuous_const.add
    ((continuous_const.mul (continuous_radius j)).pow q)).sub continuous_const

theorem loss_insert {A : Finset Tag} {j : Tag} (hj : j ∉ A) (q : ℕ) (σ : Channel.Field) :
    loss (insert j A) q σ =
      penalty j q σ + (1 + penalty j q σ) * loss A q σ := by
  rw [loss,prod_insert hj,loss]
  ring

theorem loss_eq (A : Finset Tag) (q : ℕ) (σ : Channel.Field) :
    loss A q σ = (∑ S ∈ A.powerset, large S q σ) - 1 := by
  rw [loss,prod_one_add]
  rfl

variable {m : Tag → ℝ} {B : Tag → Tag → ℝ} {A : Finset Tag} {q : ℕ}
    {μ : Channel.State}

theorem Small.loss_bound (h : Small A m B q) (hw : WordBound μ A m B)
    (hB : ∀ i j, B i j = B j i) (hq : Even q) :
    (∫ σ, loss A q σ ∂μ.toMeasure) ≤ (1 + rate q) ^ A.card - 1 := by
  have hi (S : Finset Tag) : Integrable (large S q) μ.toMeasure :=
    (continuous_large S q).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [loss_eq]
  have ht : Integrable (fun σ => ∑ S ∈ A.powerset, large S q σ) μ.toMeasure :=
    integrable_finsetSum _ fun S _ => hi S
  rw [integral_sub ht (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_finsetSum _ (fun S _ => hi S)]
  refine sub_le_sub ?_ le_rfl
  have he := prod_one_add (f := fun _ => rate q) A
  simp only [prod_const] at he
  rw [he]
  exact sum_le_sum fun _ hS => h.large_bound hw hB (mem_powerset.mp hS) hq

theorem loss_linear {n : ℕ} (h : n * rate q ≤ 1 / 2) :
    (1 + rate q) ^ n - 1 ≤ 2 * n * rate q := by
  rcases n.eq_zero_or_pos with rfl|hn
  · norm_num
  have hp := rate_nonneg q
  have h₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h₂ : rate q ≤ 1 := by nlinarith
  have hb := one_add_mul_le_pow (show -2 ≤ -rate q by linarith) n
  have he := mul_le_mul_of_nonneg_right hb (pow_nonneg (by linarith : 0 ≤ 1 + rate q) n)
  rw [← mul_pow] at he
  have ht := he.trans (pow_le_one₀ (by nlinarith) (by nlinarith))
  have hu : (1 + rate q) ^ n ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h (pow_nonneg (by linarith : 0 ≤ 1 + rate q) n)]
  nlinarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ n * rate q)]

end Signs.Tail

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
