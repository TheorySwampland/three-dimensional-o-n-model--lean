module

public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Expand
public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Scale
import Mathlib.Tactic

/-! Unnormalized cyclic estimate for a product of translated finite differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic

open PhaseDiagram.Decay.Deficit Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {I : Type} [Fintype I] [DecidableEq I] {D Q U : Matrix I I ℝ} {P k m : ℕ}

variable {L : ℕ}

theorem step_count (k q : Fin m → ℕ) (hq : ∀ i, 2*P ≤ q i)
    (hlen : ∑ i, (2 * (2*P + k i) + q i) = L) :
    2*P*m + (∑ i, (2*(2*P+k i) + (q i-2*P))) = L := by
  have h : 2*P*m = ∑ _ : Fin m, 2*P := by
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
  rw [h, ← sum_add_distrib, ← hlen]
  exact sum_congr rfl fun i _ => by have := hq i; omega

theorem bound (hm : 0 < m) (hP : 0 < P)
    (hD : D.PosSemidef) (hG : ‖D‖ ≤ ‖Q‖ ^ 2) (hU : ‖U‖ ≤ 1)
    (k q : Fin m → ℕ) (X : Fin m → Matrix I I ℝ)
    (hX : ∀ i, ‖X i‖ ≤ 1) (hq : ∀ i, 2*P ≤ q i)
    (hlen : ∑ i, (2 * (2*P + k i) + q i) = L) :
    |∑ j : (i : Fin m) → Fin (k i + 1), (∏ i, coeff (k i) (j i)) *
      (List.ofFn fun i => D ^ (P + (j i).val) * X i * D ^ (P + (k i - (j i).val)) *
        (U ^ (3*P + k i) * Q ^ (q i - 2*P)) * D ^ P).prod.trace| ≤
      (D ^ (P*m)).trace * ‖Q‖ ^ (L - 2*P*m) * ∏ i, (2 * (k i : ℝ) / P) ^ k i := by
  let Y (i : Fin m) := U ^ (3*P + k i) * Q ^ (q i - 2*P)
  rw [← difference_trace D P k X Y, mul_assoc]
  refine (trace_right hm hD P (fun i => difference D P (k i) (X i) * Y i)).trans
    (mul_le_mul_of_nonneg_left ?_ (hD.pow _).trace_nonneg)
  have hlen' := step_count k q hq hlen
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
    single_bound hD hG hU hP (k i) (q i) (X i) (hX i))).trans_eq ?_
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← hlen', Nat.add_sub_cancel_left]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic
end
