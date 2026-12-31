module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Attach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Count fixed-size connected supports containing one site by
applying the finite attachment estimate at constant weight. No
uniform finite universe of possible supports has to be fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Count

open Finset Shield.Frontier.Letter
open Real (exp)
open scoped Classical

variable {I : Type} {D : ℝ} {S : Finset (Finset I)} {n : ℕ} {x : I} {E : I → Finset I}

def base (D : ℝ) := exp 1 * (exp 1 * D)

theorem base_one (hd : 1 ≤ D) : 1 ≤ base D :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one)
    (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hd)

private theorem bound (hd : 1 ≤ D) (he : ∀ i, ((E i).card:ℝ) ≤ D)
    (x : I) (T : Finset I) :
    attached E (fun _ => (exp 1 * D)⁻¹) {x} T ≤ exp 1 := by
  have hp : 0 < D := zero_lt_one.trans_le hd
  have hw : 0 ≤ (exp 1*D)⁻¹ := by positivity
  have h₁ (i : I) (_hi : i ∈ T) :
      (exp 1 * D)⁻¹ * exp (∑ _ ∈ E i, D⁻¹) ≤ D⁻¹ := by
    have hh : ∑ _ ∈ E i, D⁻¹ ≤ 1 := by
      rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_one hp]
      exact he i
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) hw).trans_eq ?_
    field_simp
  refine (attached_bound (fun _ => hw) (fun _ => (inv_nonneg.mpr hp.le)) h₁ {x}).trans
    (Real.exp_le_exp.mpr ?_)
  have hb : (T ∩ {x}).card ≤ 1 := (card_le_card inter_subset_right).trans_eq (card_singleton x)
  rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_one hp]
  exact le_trans (by exact_mod_cast hb) hd

theorem root (hd : 1 ≤ D) (he : ∀ i, ((E i).card:ℝ) ≤ D)
    (hs : ∀ V ∈ S, x ∈ V ∧ Attached E {x} V ∧ V.card = n) :
    (S.card:ℝ) ≤ base D ^ n := by
  rcases S.eq_empty_or_nonempty with rfl|hn
  · rw [card_empty,Nat.cast_zero]
    exact pow_nonneg (zero_le_one.trans (base_one hd)) _
  obtain ⟨V,hV⟩ := hn
  have hn' : 0 < n := (card_pos.mpr ⟨x,(hs V hV).1⟩).trans_eq (hs V hV).2.2
  let T := S.biUnion id
  have hp : 0 < D := zero_lt_one.trans_le hd
  have h₁ : (S.card:ℝ)*((exp 1*D)⁻¹)^n ≤ exp 1 := by
    refine le_trans ?_ (bound hd he x T)
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_congr rfl fun W hW => show ((exp 1*D)⁻¹)^n =
      ∏ _ ∈ W, (exp 1*D)⁻¹ from by rw [prod_const,(hs W hW).2.2]).trans_le ?_
    refine sum_le_sum_of_subset_of_nonneg (fun W hW => ?_) (fun _ _ _ => by positivity)
    exact mem_filter.mpr ⟨mem_powerset.mpr (fun i hi => mem_biUnion.mpr ⟨W,hW,hi⟩),(hs W hW).2.1⟩
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at h₁
  rw [base,mul_pow]
  exact h₁.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ (Real.one_le_exp zero_le_one) hn'.ne')
    (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Count
end
