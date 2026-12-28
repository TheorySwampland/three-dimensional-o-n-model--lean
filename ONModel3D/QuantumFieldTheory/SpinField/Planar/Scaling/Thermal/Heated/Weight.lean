module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Factor

/-! The normalization of the recurrence agrees with the product of
leg weights up to a constant depending only on the arity and the
exponent. Both columns use this same factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated

open Heat Finset
open QFTInfra.Foundation (Config)

variable {n N : ℕ} {x : Config 2 n} {d : Fin n → ℝ} {t c κ : ℝ}

def weight (d : Fin n → ℝ) (κ : ℝ) : ℝ := ∏ i, d i ^ κ

theorem weight_pos (hd : Component.Distances x d) (κ : ℝ) : 0 < weight d κ :=
  prod_pos fun i _ => Real.rpow_pos_of_pos (hd.interval i).1 κ

theorem weight_le_one (hd : Component.Distances x d) (hκ : 0 ≤ κ) :
    weight d κ ≤ 1 :=
  prod_le_one₀ (fun i _ => Real.rpow_nonneg (hd.interval i).1.le _)
    (fun i _ => Real.rpow_le_one (hd.interval i).1.le (hd.interval i).2 hκ)

theorem weight_bound (hd : Component.Distances x d)
    (hκ : 0 ≤ κ) (hn : n ≤ N) (ht : 0 < t) (A : Finset (Fin n)) (c : ℝ) :
    t ^ (κ * A.card) * weight d κ ≤ ((2:ℝ) ^ κ) ^ N * weight (factor d A c t) κ := by
  have hpos (j : Fin n) : 0 < factor d A c t j := by
    unfold factor
    split
    · exact mul_pos ht (hd.interval j).1
    exact (half_pos (hd.interval j).1).trans_le (le_max_right ..)
  have h₂ := Real.one_le_rpow (show (1:ℝ) ≤ 2 by norm_num) hκ
  have hp (i : Fin n) : (if i ∈ A then t ^ κ else 1) * d i ^ κ ≤
      2 ^ κ * factor d A c t i ^ κ := by
    by_cases hi : i ∈ A
    · rw [ite_eq_left hi, factor, ite_eq_left hi, Real.mul_rpow ht.le (hd.interval i).1.le]
      exact le_mul_of_one_le_left (by have := (hd.interval i).1; positivity) h₂
    rw [ite_eq_right hi,one_mul,← Real.mul_rpow zero_le_two (hpos i).le]
    apply Real.rpow_le_rpow (hd.interval i).1.le _ hκ
    rw [factor,ite_eq_right hi]
    linarith only [le_max_right c (d i / 2)]
  have he := prod_le_prod₀ (s := univ) (fun i _ => show
    0 ≤ (if i ∈ A then t ^ κ else 1) * d i ^ κ from
      mul_nonneg (by split <;> positivity) (Real.rpow_nonneg (hd.interval i).1.le _))
    (fun i _ => hp i)
  rw [prod_mul_distrib,prod_ite_mem_eq A (fun _ => t ^ κ),prod_const,
    ← Real.rpow_mul_natCast ht.le,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at he
  exact he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₂ hn)
    (prod_nonneg fun i _ => Real.rpow_nonneg (hpos i).le _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated
