module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price.Product.Increment
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Average over one more index. Keeping the original denominator
through every deletion allows the same square bound at all depths. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price

open Finset

variable {ι : Type} [DecidableEq ι] {K : ι → ι → ℝ} {B : ι → ℝ}

variable {k : ℕ} {M : ℝ}

omit [DecidableEq ι] in
private theorem one_column (T : Finset ι) (hk : 1 ≤ k) (ht : T.card < k)
    (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) :
    (1 + ∑ i ∈ T, u i / (k:ℝ)) ^ 2 ≤ 2 * (1 + (∑ i ∈ T, (u i)^2) / k) := by
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have he := (sq_sum_le_card_mul_sum_sq (s := T) (f := u)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht.le) (sum_nonneg fun i _ => sq_nonneg _))
  have hs : (∑ i ∈ T, u i / (k:ℝ)) ^ 2 ≤ (∑ i ∈ T, (u i)^2) / k := by
    rw [← sum_div,div_pow,div_le_div_iff₀ (sq_pos_of_pos hp) hp]
    linarith only [mul_le_mul_of_nonneg_right he hp.le]
  have hv : 0 ≤ ∑ i ∈ T, u i / (k:ℝ) :=
    sum_nonneg fun i _ => div_nonneg (hu i) hp.le
  linarith only [hs,sq_nonneg ((∑ i ∈ T, u i / (k:ℝ)) - 1),hv]

/-- Sum the column charge of every possible insertion. -/
theorem column (I : Finset ι) (hK : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hB : ∀ i, 0 ≤ B i) (hm : ∑ i ∈ I, B i ≤ M)
    (he : ∀ j ∈ I, (∑ i ∈ I, B i * (K i j)^2) ≤ M)
    (hk : 1 ≤ k) (T : Finset ι) (hT : T ⊆ I) (ht : T.card < k) :
    ∑ j ∈ I \ T, 2 * B j * (1 + ∑ i ∈ T, K i j / (k:ℝ))^2 ≤ 8*M := by
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hn := (sum_nonneg (s := I) (fun i _ => hB i)).trans hm
  have h₁ : ∑ j ∈ I, B j * ((∑ i ∈ T, (K i j)^2) / (k:ℝ)) ≤ M := by
    simp only [← mul_div_assoc,mul_sum,← sum_div]
    rw [sum_comm,div_le_iff₀ hp]
    calc
      _ ≤ ∑ _i ∈ T, M := by
        refine sum_le_sum fun i hi => ?_
        refine le_trans (le_of_eq ?_) (he i (hT hi))
        exact sum_congr rfl fun j _ => by rw [hs i j]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht.le) hn
  have h₂ := sum_le_sum (s := I) fun j _ => mul_le_mul_of_nonneg_left
    (one_column T hk ht (fun i => K i j) (fun i => hK i j))
    (mul_nonneg zero_le_two (hB j))
  refine le_trans (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun j _ _ =>
    mul_nonneg (mul_nonneg zero_le_two (hB j)) (sq_nonneg _))) (h₂.trans ?_)
  simp only [show ∀ x y : ℝ, 2*x*(2*(1+y)) = 4*x+4*(x*y) by intros; ring,
    sum_add_distrib,← mul_sum]
  linarith only [hm,h₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price
end
