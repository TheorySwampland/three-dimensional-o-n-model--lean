module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition.Template
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Backward restoration from a geometric sequence of cubes

The linear correction to the power exactly pays for one restoration
step. This avoids a logarithmic loss even when the prediction contracts
with the very exponent sought in the estimate.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter
open scoped Topology

namespace ContactGrid

private theorem restore_potential {Q σ C : ℝ} (hQ : 1 < Q) (hσ : 0 < σ) (hs : σ < 1)
    (hC : 0 < C) :
    ∃ (D : ℝ) (V : ℝ → ℝ), 0 < D ∧
      (∀ x, 0 < x → V x ≤ D * x ^ σ) ∧
      (∀ x, 0 < x → x ≤ 1 → 0 ≤ V x) ∧
      (∀ x, 0 < x → 1 ≤ Q * x → C ≤ V x) ∧
      (∀ x, 0 < x → Q * x < 1 → C * (Q * x) + Q ^ (-σ) * V (Q * x) ≤ V x) := by
  let B := C * Q / (Q ^ (1 - σ) - 1)
  let D := (C + B) * Q ^ σ
  let V (x : ℝ) := D * x ^ σ - B * min x 1
  have hQ₀ := one_pos.trans hQ
  have hden := sub_pos.mpr (Real.one_lt_rpow hQ (sub_pos.mpr hs))
  have hB : 0 < B := div_pos (mul_pos hC hQ₀) hden
  have hD : 0 < D := mul_pos (add_pos hC hB) (Real.rpow_pos_of_pos hQ₀ _)
  refine ⟨D, V, hD, fun x hx => sub_le_self _ (mul_nonneg hB.le
    (le_min hx.le zero_le_one)), ?_, ?_, ?_⟩
  · intro x hx hx'
    unfold V
    rw [min_eq_left hx', sub_nonneg]
    have hBD : B ≤ D := (le_add_of_nonneg_left hC.le).trans
      (le_mul_of_one_le_right (add_pos hC hB).le (Real.one_le_rpow hQ.le hσ.le))
    exact mul_le_mul hBD (Real.self_le_rpow_of_le_one hx.le hx' hs.le) hx.le hD.le
  · intro x hx h
    unfold V D
    rw [le_sub_iff_add_le, mul_assoc, ← Real.mul_rpow hQ₀.le hx.le]
    exact (add_le_add le_rfl (mul_le_of_le_one_right hB.le (min_le_right _ _))).trans
      (le_mul_of_one_le_right (add_pos hC hB).le (Real.one_le_rpow h hσ.le))
  · intro x hx hsmall
    have he : B * (Q ^ (1 - σ) - 1) = C * Q := div_mul_cancel₀ _ hden.ne'
    rw [sub_eq_add_neg 1 σ, Real.rpow_add hQ₀, Real.rpow_one] at he
    have hi : Q ^ (-σ) * Q ^ σ = 1 := by
      rw [← Real.rpow_add hQ₀, neg_add_cancel, Real.rpow_zero]
    unfold V
    rw [Real.mul_rpow hQ₀.le hx.le, min_eq_left hsmall.le]
    calc
      _ = D * x ^ σ * (Q ^ (-σ) * Q ^ σ) +
          (C * Q - B * (Q * Q ^ (-σ))) * x := by ring
      _ = D * x ^ σ - B * x := by rw [hi, ← he]; ring
      _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hB.le) _

/-- Iterate through admissible observables without choosing a global
sequence of cutoffs. Both the observation and its charge may change at
each step. The error need not be positive. -/
theorem restore_bound {q : ℕ} {σ C : ℝ} (hq : 2 ≤ q) (hσ : 0 < σ) (hs : σ < 1)
    (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (b : Spacing) (Good : ℕ → Observable → Prop)
      (P E : ℕ → Observable → ℝ),
      (∀ t X, Good t X → 0 < t) →
      (∀ t X, Good t X → 0 ≤ P t X) →
      (∀ t X, Good t X → 1 ≤ b.val * ((q*t : ℕ) : ℝ) → E t X ≤ C * P t X) →
      (∀ t X, Good t X → b.val * ((q*t : ℕ) : ℝ) < 1 →
        ∃ Y, Good (q*t) Y ∧ P (q*t) Y ≤ (q : ℝ) ^ (-σ) * P t X ∧
          E t X ≤ C * P t X * (b.val * ((q*t : ℕ) : ℝ)) + E (q*t) Y) →
      ∀ t X, Good t X → E t X ≤ D * P t X * (b.val * (t : ℝ)) ^ σ := by
  have hQ : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q from hq)
  obtain ⟨D, V, hD, hu, hv, hb, hw⟩ := restore_potential hQ hσ hs hC
  refine ⟨D, hD, ?_⟩
  intro b Good P E ht hp hstop hstep t X hX
  let x (s : ℕ) := b.val * (s : ℝ)
  have hx (s Z) (hz : Good s Z) : 0 < x s := mul_pos b.property (Nat.cast_pos.mpr (ht s Z hz))
  have he (s : ℕ) : x (q * s) = (q : ℝ) * x s := by
    unfold x
    rw [Nat.cast_mul, mul_left_comm]
  have hbase (s Z) (hz : Good s Z) (h : 1 ≤ x (q*s)) : E s Z ≤ V (x s) * P s Z :=
    (hstop s Z hz h).trans (mul_le_mul_of_nonneg_right (hb _ (hx s Z hz)
      (h.trans_eq (he s))) (hp s Z hz))
  have hiter (k : ℕ) : ∀ s Z, Good s Z → 1 ≤ (q : ℝ) ^ k * x s →
      E s Z ≤ V (x s) * P s Z := by
    induction k with
    | zero =>
      intro s Z hz h
      rw [pow_zero, one_mul] at h
      exact hbase s Z hz (by
        rw [he]
        exact h.trans (le_mul_of_one_le_left (hx s Z hz).le hQ.le))
    | succ k ih =>
      intro s Z hz h
      rcases le_or_gt 1 (x (q*s)) with h₀ | h₀
      · exact hbase s Z hz h₀
      obtain ⟨Y, hY, hy, hz'⟩ := hstep s Z hz h₀
      rw [pow_succ, mul_assoc, ← he] at h
      have hv' := hv _ (hx _ _ hY) h₀.le
      have hi := (ih _ _ hY h).trans (mul_le_mul_of_nonneg_left hy hv')
      have hw' := hw _ (hx s Z hz) ((he s).symm.trans_lt h₀)
      rw [← he] at hw'
      refine hz'.trans ((add_le_add le_rfl hi).trans ?_)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hw' (hp s Z hz))
      change C * P s Z * x (q*s) + _ ≤ _
      exact le_of_eq (by ring)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / x t) hQ
  have hl := hiter k t X hX ((div_lt_iff₀ (hx t X hX)).mp hk).le
  exact hl.trans ((mul_le_mul_of_nonneg_right (hu _ (hx t X hX)) (hp t X hX)).trans_eq
    (mul_right_comm D _ _))

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
