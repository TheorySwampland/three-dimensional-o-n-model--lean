module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Budget.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Endpoint
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Edge

/-! Charge the symmetric endpoint error on a transport plan to the same
budget as the slope errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Budget

open MeasureTheory Split Moment Finset

theorem edge (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
      {u v : E → V} {J : E → ℝ}, Network u v J D → ∀ (s : E → ℝ) {d : V → ℝ}, Box d →
      ∀ {π : Measure ((V → ℝ) × (V → ℝ))},
      Transport.IsPlan (law d (plus u v J s d)) (law d (minus u v J s d)) π →
      ∀ (K : ℕ) {l r b k : ℝ}, 1 ≤ l → 0 < r → r ≤ 1 → 0 ≤ b → 1 ≤ k → b^2 ≤ k^(1-l) →
      (∫ z, Amplify.edge b d z ∂π) ≤
        C*(1+(K:ℝ))^4*(Charge.budget u v J s d l r k K + r * Fintype.card V) := by
  obtain ⟨C,hC,hc⟩ := endpoint D
  refine ⟨2*C, by positivity, ?_⟩
  intro V E _ _ _ u v J h s d hd π hπ K l r b k hl hr hr' hb _ hk
  rw [Amplify.edge_integral h hd s b hπ]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hc h s hd i K hl hr hb)
    zero_le_two).trans ?_
  rw [← Finset.mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← Finset.mul_sum,
    sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [budget_eq]
  have hs : 1 ≤ r ^ (-l) :=
    (Real.rpow_zero r).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hr hr' (by linarith only [hl]))
  have ha := mul_le_mul_of_nonneg_right hk (retained_nonneg h s hd l r)
  have ht := le_mul_of_one_le_left (add_nonneg (tail_nonneg h s hd K)
    (mul_nonneg (Real.exp_pos (-(K:ℝ))).le (Nat.cast_nonneg (α := ℝ) (Fintype.card V)))) hs
  change b^2 * retained u v J s d l r + Fintype.card V * r + tail u v J s d K +
    Fintype.card V * Real.exp (-(K:ℝ)) ≤ _
  linarith only [ha, ht, discarded_nonneg h s hd r]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Budget
end
