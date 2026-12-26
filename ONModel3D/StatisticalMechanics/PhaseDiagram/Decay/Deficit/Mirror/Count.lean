module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Depth
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Expand

/-! The power saved by large components absorbs their combinatorial growth, deficit-mirror.md,
L4. Positive per-label factors are charged even in the large components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror

open Finset

open MeasureTheory
open Table.Partition (expo)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)

/-- The extra factor per label in a component of size `m`. -/
def rare (C δ X : ℝ) (m : ℕ) : ℝ := if 2 < m then (m:ℝ)^C * X^(-δ) else 1

/-- The common estimate on connected coefficients, including the factor for exceptional slots. -/
def allowance (C δ X P z : ℝ) (m t : ℕ) : ℝ :=
  (P * rare C δ X m)^m * z^t

variable {X P z C δ κ : ℝ} {m t : ℕ}

theorem rare_le (hX : 1 ≤ X) (hC : 0 ≤ C) (hκ : κ * (C+1) ≤ δ)
    (hm : (m:ℝ) ≤ X^κ) (h : 2 < m) : rare C δ X m ≤ X^(-κ) := by
  have hx := zero_lt_one.trans_le hX
  rw [rare, ite_eq_left h]
  calc (m:ℝ)^C * X^(-δ) ≤ (X^κ)^C * X^(-δ) := by gcongr
    _ = X^(κ*C + -δ) := by rw [Real.rpow_add hx, Real.rpow_mul hx.le]
    _ ≤ X^(-κ) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)

theorem allowance_le (hX : 1 ≤ X) (hC : 0 ≤ C) (hκ : κ * (C+1) ≤ δ)
    (hm : (m:ℝ) ≤ X^κ) (hm' : 0 < m) (hP : 0 ≤ P) (hz : 0 ≤ z) :
    allowance C δ X P z m t ≤ share 1 (X^(-κ)/9) (m-1) * ((9*P)^m * z^t) := by
  have hx := zero_lt_one.trans_le hX
  rw [allowance, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  by_cases h : 2 < m
  · rw [share, ite_eq_right (by omega), ite_eq_right (by omega), Nat.sub_add_cancel hm',
      ← mul_pow]
    have h₁ := rare_le hX hC hκ hm h
    refine pow_le_pow_left₀ (by rw [rare, ite_eq_left h]; positivity) ?_ _
    exact (mul_le_mul_of_nonneg_left h₁ hP).trans_eq (by ring)
  · have hs : share 1 (X^(-κ)/9) (m-1) = 1 := by
      rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl <;> norm_num [share]
    rw [hs, rare, ite_eq_right h, one_mul, mul_one]
    exact pow_le_pow_left₀ hP (by linarith) _

theorem rare_parameters (hX : 1 ≤ X) (hκ : 0 ≤ κ) (hm : (m:ℝ) ≤ X^κ) :
    0 ≤ X^(-κ)/9 ∧ X^(-κ)/9 ≤ 1/9 ∧ (m:ℝ) * (X^(-κ)/9) ≤ 1 := by
  have hx := zero_lt_one.trans_le hX
  have hp := Real.one_le_rpow hX hκ
  rw [Real.rpow_neg hx.le]
  refine ⟨by positivity, div_le_div_of_nonneg_right (inv_le_one_of_one_le₀ hp) (by norm_num), ?_⟩
  calc (m:ℝ) * ((X^κ)⁻¹/9) ≤ X^κ * ((X^κ)⁻¹/9) := by gcongr
    _ = 1 / 9 := by field_simp
    _ ≤ 1 := by norm_num

namespace Layout

variable {B f n g W R k K : ℕ} {ε b : ℝ} {A : Layout B f}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The count, simultaneously for weak and strong choices of the cell exponent. -/
theorem Good.count (h : A.Good g W R k K ε b) (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) (hX : 1 ≤ X) (hC : 0 ≤ C) (hκ₀ : 0 ≤ κ) (hκ : κ * (C+1) ≤ δ)
    (hm : ((f+n:ℕ):ℝ) ≤ X^κ) (hP : 0 ≤ P) (hz : 0 ≤ z)
    (hc : ∀ r : Fin n → Fin B, ∀ D : Finset (Tag f n), D.Nonempty →
      |A.block i j ν R K r D| ≤ allowance C δ X P z #D #(D ∩ A.except n)) :
    |A.value i j ν R K n| ≤ (B:ℝ)^n * ((27*P)^(f+n) * half (f+n) * z^#A.T) := by
  obtain ⟨hθ, hθ', hθm⟩ := rare_parameters hX hκ₀ hm
  let q := fun l => (9 * P) * A.charge n z l
  have hq (l) : 0 ≤ q l := by unfold q charge; split <;> positivity
  have hprod (D : Finset (Tag f n)) : ∏ i ∈ D, q i = (9*P)^#D * z^#(D ∩ A.except n) := by
    rw [← prod_charge, ← prod_const, ← prod_mul_distrib]
  have h₁ (r : Fin n → Fin B) :
      |expo (A.block i j ν R K r) univ| ≤ (27*P)^(f+n) * half (f+n) * z^#A.T := by
    have hd (D : Finset (Tag f n)) (hD : D ⊆ univ) (hne : D.Nonempty) :
        |A.block i j ν R K r D| ≤ share 1 (X^(-κ)/9) (#D - 1) * ∏ i ∈ D, q i := by
      rw [hprod]
      have hm' : (#D : ℝ) ≤ X^κ := (Nat.cast_le.2 ((card_le_card hD).trans_eq (tag_card f n))).trans hm
      exact (hc r D hne).trans (allowance_le hX hC hκ hm' (card_pos.2 hne) hP hz)
    have hl := component_count le_rfl hθ hθ' hθm hq hd univ subset_rfl (tag_card f n).le
    rw [hprod, univ_inter, except_card, tag_card, mul_one] at hl
    exact hl.trans_eq (by rw [show (27:ℝ)*P = 3*(9*P) by ring, mul_pow (3:ℝ) (9*P)]; ring)
  rw [h.value_eq hr hs]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun r _ => h₁ r).trans_eq ?_)
  rw [nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]

end Layout

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror
end
