module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Observed

/-! For a scalar insertion, the larger radius pays for all choices of three new slots.
See positive/single.md (4)–(6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One.Cubic

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

open Ladder.Insert (Pick Old oneRow)
variable {V : Type} [Fintype V] [DecidableEq V] {k K J m : ℕ} {Λ : Scale V}
  {q u : ℝ}

omit [Fintype V] [DecidableEq V] in
theorem coef (Λ : Scale V) (z : Fin (3+k) → V) (S : Pick 3 k) :
    Λ.coef z S ≤ (Λ.v^3)⁻¹ := by
  have hv := Λ.v_pos
  refine (Λ.coef_le z S).trans (mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.mpr ?_))
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.factorial_le (by omega))) (by positivity)

theorem count (hq : 0 ≤ q) (hq' : q ≤ 1/2) (k : ℕ) :
    Fintype.card (Pick 3 k) * q^k ≤ 8 := by
  rw [Pick.card_pick]
  have hc : ((3+k).choose 3:ℝ) ≤ 2^(3+k) := by exact_mod_cast Nat.choose_le_two_pow (3+k) 3
  refine (mul_le_mul hc (pow_le_pow_left₀ hq hq' _) (by positivity) (by positivity)).trans ?_
  rw [pow_add,mul_assoc,← mul_pow]
  norm_num

variable (Λ : Scale V) (P : Pick 3 k → Prop) [DecidablePred P]
  (X : (Fin 3 → V) → ℝ) (Y : (Fin k → V) → ℝ)

omit [DecidableEq V] in
theorem pick_sq (S : Pick 3 k) :
    (∑ z : Fin (3+k) → V,
      (if P S then Λ.coef z S * (X (S.split z).1 * (q^k * Y (S.split z).2)) else 0)^2) ≤
      ((Λ.v^3)⁻¹ * q^k)^2 * ((∑ x, X x ^ 2) * ∑ y, Y y ^ 2) := by
  rw [← Equiv.sum_comp S.split.symm,Fintype.sum_prod_type,sum_mul,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun y _ => ?_
  split_ifs
  · rw [S.split.apply_symm_apply,mul_pow]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Λ.coef_nonneg _ _) (coef Λ _ _) 2)
      (sq_nonneg _)).trans_eq ?_
    ring
  · rw [zero_pow two_ne_zero]
    positivity

omit [DecidableEq V] in
theorem grade (hq : 0 ≤ q) (hq' : q ≤ 1/2) :
    (∑ z : Fin (3+k) → V,
      (∑ S : Pick 3 k, if P S then Λ.coef z S * (X (S.split z).1 * (q^k * Y (S.split z).2))
        else 0)^2) ≤ (8 * (Λ.v^3)⁻¹)^2 * ((∑ x, X x ^ 2) * ∑ y, Y y ^ 2) := by
  let F := fun (z : Fin (3+k) → V) (S : Pick 3 k) =>
    if P S then Λ.coef z S * (X (S.split z).1 * (q^k * Y (S.split z).2)) else 0
  let N := (Fintype.card (Pick 3 k):ℝ)
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have h (z : Fin (3+k) → V) : (∑ S, F z S)^2 ≤ N * ∑ S, F z S ^ 2 := by
    simpa [N] using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (F z)
  refine (sum_le_sum fun z _ => h z).trans ?_
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun S _ => pick_sq (q := q) Λ P X Y S) hn).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hv := Λ.v_pos
  have hc := mul_le_mul_of_nonneg_right (count hq hq' k)
    (by positivity : 0 ≤ (Λ.v^3)⁻¹)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 2)
    (by positivity))
  unfold N
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One.Cubic
end
