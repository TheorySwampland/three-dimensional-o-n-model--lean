module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Rest

/-! The cost of the missing legs, end of the proof of summable/duration.md (1). Every
missing leg pays `s`, the square root of the inverse scale, and only positions with a
missing leg lose the factor `c`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

variable {l h k : ℕ}

theorem degree_le (S T : Finset (Leg l)) (a : Atom l) : degree S T a ≤ 2 := by
  have hb (S : Finset (Leg l)) (a : Fin l) : (S.filter fun s => s.1 = a).card ≤ 2 := by
    refine (Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _) ?_).trans_eq
      (Fintype.card_fin 2)
    intro x hx y hy he
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he
  rcases a with a | a
  · exact hb S a
  · exact hb T a

theorem sum_degree (S T : Finset (Leg l)) : ∑ a, degree S T a = S.card + T.card := by
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·)
    (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm
    (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm

theorem sum_missing {S T : Finset (Leg l)} (hS : S.card + h = 2 * l) (hT : T.card + h = 2 * l) :
    ∑ a, (2 - degree S T a) = 2 * h := by
  have he : ∑ a, (2 - degree S T a) + ∑ a, degree S T a = 2 * (2 * l) := by
    rw [← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun a _ => Nat.sub_add_cancel (degree_le S T a)]
    simp [two_mul, mul_comm]
    ring
  rw [sum_degree] at he
  omega

/-- The product over all positions in units of the double charge. -/
theorem prod_degree_le {S T : Finset (Leg l)} (hS : S.card + h = 2 * l)
    (hT : T.card + h = 2 * l) (hk : h ≤ k) {X : ℕ → ℝ} {s c G : ℝ} (hs : 0 ≤ s)
    (hc : 0 < c) (hc1 : c ≤ 1) (hG : 0 ≤ G) (hX : ∀ e ≤ 2, 0 ≤ X e) (h2 : X 2 ≤ G)
    (h1 : s * X 1 ≤ G * c⁻¹) (h0 : s ^ 2 * X 0 ≤ G * c⁻¹) :
    s ^ (2 * h) * ∏ a, X (degree S T a) ≤ G ^ (2 * l) * c⁻¹ ^ (2 * k) := by
  have hci : 1 ≤ c⁻¹ := (one_le_inv₀ hc).mpr hc1
  have hstep (e : ℕ) (he : e ≤ 2) : s ^ (2 - e) * X e ≤ G * c⁻¹ ^ (2 - e) := by
    interval_cases e
    · refine h0.trans (mul_le_mul_of_nonneg_left ?_ hG)
      simpa using pow_le_pow_right₀ hci one_le_two
    · simpa using h1
    · simpa using h2
  rw [← sum_missing hS hT, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine (Finset.prod_le_prod₀ (fun a _ => mul_nonneg (pow_nonneg hs _)
    (hX _ (degree_le S T a))) fun a _ => hstep _ (degree_le S T a)).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_missing hS hT, Finset.prod_const,
    Finset.card_univ, show Fintype.card (Atom l) = 2 * l by simp [two_mul]]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hci (by omega)) (pow_nonneg hG _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
