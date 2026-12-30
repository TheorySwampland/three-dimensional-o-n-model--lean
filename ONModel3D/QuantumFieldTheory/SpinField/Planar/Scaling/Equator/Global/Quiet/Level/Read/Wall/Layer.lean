module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Excess
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On each of n squared layers the loss consists of a cubic term, a
likelihood correction and a nonnegative local term. A first moment
of the product of the local terms suffices to control the upper tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall

open Real MeasureTheory Finset
open Prior.Volume (Config integrable)

variable {I : Type*} [Fintype I] {μ : Measure Config} [IsProbabilityMeasure μ]
    {f : Config → ℝ} {X D : I → Config → ℝ} {A K : ℝ} {n : ℕ}

/-- Deterministic and random costs on the same collection of layers. -/
structure Layers (μ : Measure Config) (f : Config → ℝ) (A K : ℝ) (n : ℕ)
    (X D : I → Config → ℝ) : Prop where
  count : Fintype.card I = n^2
  loss : ∀ i, Expense μ (D i) A
  continuous : ∀ i, Continuous (X i)
  nonneg : ∀ i x, 0 ≤ X i x
  local_bound : (∫ x, ∏ i, X i x ∂μ) ≤ (K*(n:ℝ)^3)^(n^2)
  total : ∀ i x, f x ≤ K*(n:ℝ)^3 + D i x + X i x

def threshold (A K : ℝ) := K + A*(A+12) + exp 10 * K

theorem threshold_pos (ha : 1 ≤ A) (hk : 0 < K) : 0 < threshold A K := by
  unfold threshold
  positivity

namespace Layers

private theorem likelihood (h : Layers μ f A K n X D) (ha : 1 ≤ A) (hn : 1 ≤ n) :
    (∫ x, exp (-(A+12)*(n:ℝ)^2) * ∑ i, exp (D i x/A) ∂μ) ≤ exp (-10*(n:ℝ)^2) := by
  have hi (i : I) (_ : i ∈ univ) := integrable (h.loss i).continuous_exp μ
  rw [integral_const_mul,integral_finsetSum _ hi]
  have hc := sum_le_sum (s := univ) fun i _ => (h.loss i).bound
  rw [sum_const,nsmul_eq_mul,card_univ,h.count,Nat.cast_pow] at hc
  have hs : 1 ≤ (n:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hn)
  have hm : (n:ℝ)^2 * A ≤ exp ((n:ℝ)^2) * exp A := mul_le_mul
    (le_add_of_nonneg_right zero_le_one |>.trans (add_one_le_exp _))
    (le_add_of_nonneg_right zero_le_one |>.trans (add_one_le_exp _))
    (zero_le_one.trans ha) (exp_pos _).le
  refine (mul_le_mul_of_nonneg_left (hc.trans hm) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [hs,mul_le_mul_of_nonneg_left hs (zero_le_one.trans ha)]

omit [IsProbabilityMeasure μ] in
private theorem product (h : Layers μ f A K n X D) (hk : 0 < K) (hn : 1 ≤ n) :
    (∫ x, (exp 10 * (K*(n:ℝ)^3))⁻¹^(n^2) * ∏ i, X i x ∂μ) ≤ exp (-10*(n:ℝ)^2) := by
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h.local_bound (by positivity)).trans_eq ?_
  have hv : K*(n:ℝ)^3 ≠ 0 := by positivity
  rw [← mul_pow,mul_inv_rev,mul_right_comm,inv_mul_cancel₀ hv,one_mul,← exp_neg,
    ← exp_natCast_mul,Nat.cast_pow,mul_comm]

theorem rare (h : Layers μ f A K n X D) (ha : 1 ≤ A) (hk : 0 < K) (hn : 1 ≤ n) :
    Rare μ (fun x => f x / threshold A K) n := by
  let g := fun x => exp (-(A+12)*(n:ℝ)^2) * ∑ i, exp (D i x/A)
  let w := fun x => (exp 10 * (K*(n:ℝ)^3))⁻¹^(n^2) * ∏ i, X i x
  have hg : Continuous g := continuous_const.mul
    (continuous_finsetSum _ fun i _ => (h.loss i).continuous_exp)
  have hw : Continuous w := continuous_const.mul
    (continuous_finsetProd _ fun i _ => h.continuous i)
  have hg' (x) : 0 ≤ g x := mul_nonneg (exp_pos _).le
    (sum_nonneg fun _ _ => (exp_pos _).le)
  have hw' (x) : 0 ≤ w x := mul_nonneg (by positivity) (prod_nonneg fun i _ => h.nonneg i x)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  refine ⟨fun x => g x + w x,hg.add hw,fun x => add_nonneg (hg' x) (hw' x),?_,?_⟩
  · intro x hx
    have hb := (lt_div_iff₀ (threshold_pos ha hk)).mp hx
    rw [threshold] at hb
    by_cases hd : ∃ i, A*(A+12)*(n:ℝ)^3 ≤ D i x
    · obtain ⟨i,hi⟩ := hd
      refine le_add_of_le_of_nonneg ?_ (hw' x)
      have he := single_le_sum (s := univ) (f := fun j => exp (D j x/A))
        (fun _ _ => (exp_pos _).le) (mem_univ i)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left he (exp_pos _).le)
      rw [← exp_add,one_le_exp_iff,neg_mul,neg_add_eq_sub,sub_nonneg,
        le_div_iff₀ (zero_lt_one.trans_le ha)]
      have hs := pow_le_pow_right₀ hn' (show 2 ≤ 3 by decide)
      linarith only [hi,mul_le_mul_of_nonneg_left hs (show 0 ≤ A*(A+12) by positivity)]
    refine le_add_of_nonneg_of_le (hg' x) ?_
    have he : ∀ i, exp 10 * (K*(n:ℝ)^3) ≤ X i x := fun i => by
      have hi : D i x < A*(A+12)*(n:ℝ)^3 := lt_of_not_ge fun hs => hd ⟨i,hs⟩
      linarith only [hb,h.total i x,hi]
    have hp := prod_le_prod₀ (s := univ) (f := fun _ : I => exp 10 * (K*(n:ℝ)^3))
      (fun _ _ => by positivity) (fun i _ => he i)
    rw [prod_const,card_univ,h.count] at hp
    dsimp only [w]
    rwa [inv_pow,one_le_inv_mul₀ (by positivity)]
  rw [integral_add (integrable hg μ) (integrable hw μ)]
  refine (add_le_add (h.likelihood ha hn) (h.product hk hn)).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right exp_one_gt_two.le (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [one_le_pow₀ hn' (n := 2)]

end Layers

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall
end
