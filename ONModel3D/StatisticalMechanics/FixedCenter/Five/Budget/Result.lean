module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Budget.Scalar
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Budget.Expectation
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Budget.Edge

/-! Exterior average of the common slope budget in `centerstep/rate.md`.
All constants are independent of the graph and the cutoff degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Budget

open MeasureTheory Outer

theorem bound {N : ℕ+} (hN : 10 ≤ N.val) {C D : ℝ} (hC : 0 < C) (hD : 0 ≤ D) :
    ∃ B : ℝ, 0 < B ∧ ∃ m : ℕ,
      ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (P : Table N V E),
      Network P.u P.v P.J D → ∀ {t : ℝ}, 0 < t → t ≤ 1/2 → (∀ e, |P.s e| ≤ t) → P.Test C t →
      ∀ K : ℕ, Real.exp (-(K:ℝ)) ≤ t^2 →
        let g := fun η => Charge.budget P.u P.v P.J P.s (P.total η) 1.9999 (√t) (t^(-0.04745:ℝ)) K
        Integrable g P.γ ∧ (∫ η, g η ∂P.γ) ≤ B*(1+(K:ℝ))^m*t^(0.40014:ℝ)*Fintype.card V := by
  have hN' : 6 ≤ N.val := by omega
  have hl : (1:ℝ) ≤ 1.9999 := by norm_num
  have hl' : (1.9999:ℝ) < 2 := by norm_num
  obtain ⟨H,hH,hm⟩ := moment hN' D hl hl'
  let L := 4*D + Real.exp (Angular.price D 3)
  obtain ⟨B,hB,hb⟩ := scalar (by positivity : 0 ≤ C+2*D) (by unfold L; positivity : 0 ≤ L) hH
  refine ⟨B,hB,4*(N.val+1),?_⟩
  intro V E _ _ _ P h t ht ht' hs hP K hK g
  have ht₁ : t ≤ 1 := ht'.trans (by norm_num)
  have hr := Real.sqrt_pos.mpr ht
  have hr' : √t ≤ 1 := Real.sqrt_le_one.mpr ht₁
  obtain ⟨hi,he⟩ := expectation hN' h hl hl' hr (t^(-0.04745:ℝ)) K
  refine ⟨hi, he.trans_le ?_⟩
  obtain ⟨ha,hf⟩ := hm h K hr hr'
  have hT : tailCost P K ≤ L*t^2*Fintype.card V := by
    refine (tail_le h ht' hs K).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    rw [show L = 4*D + Real.exp (Angular.price D 3) from rfl, add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hK (Real.exp_pos _).le) _
  exact hb K ht ht₁ (Nat.cast_nonneg _) (by omega) hK (hP.displacement h ht ht₁ hs) hT ha hf

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Budget
end
