module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Budget

/-! The prefix and divided costs of a double insertion. The bound for the old matrix can
depend on the path. In particular a strong mark on that matrix can be paid using an external
moment. See positive/insert.md (8), (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut

open Matrix Finset Schatten
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

/-- Prefix costs for the product of two low coefficients on the same side, including the
adaptive case of two Hilbert–Schmidt factors. -/
theorem paid_product {A : ℝ} (hA : 1 ≤ A) (b b' : ℕ) [NeZero b] [NeZero (b+b')] : ∃ D, 0 < D ∧
    ∀ {Ω V O C : Type} [Fintype Ω] [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]
      [Fintype C] [DecidableEq C] {T : Schatten.Tree Ω} {K : ℕ} {Λ : Scale V} {n r₀ m : ℕ}
      {G : ℕ → ℕ} {fixed : ∀ M, ℕ → Fin (G M)} {θ E γ : ℝ}, Λ.A = A →
      Ranks Λ (b+b') n r₀ m → 0 ≤ θ → θ ≤ 1 → (((b+b' : ℕ):ℝ)+3)/2 ≤ θ * E → γ ≤ 1/2 →
      ∀ (π : Equiv.Perm (Fin (b+b'))) (P : ∀ k, Pick (b+b') k → Prop) [∀ k, DecidablePred (P k)]
        (time : O → ℕ) {X : Ω → Matrix O (Fin b → V) ℝ} {Y : Ω → Matrix O (Fin b' → V) ℝ}
        {W : Ω → O → Matrix (Old V n) C ℝ} {α β B₀ : Ω → ℝ}, Ready T K fixed γ time X α →
        Ready T K fixed γ time Y β → (∀ o, time o < K → T.Known (time o) fun ω => W ω o) →
        (∀ ω, Window Λ r₀ m (X ω) (Y ω) (W ω) (α ω) (β ω) (B₀ ω) E) → ∀ τ,
        Paid T K fixed θ (D * ((Λ.v^(b+b'))⁻¹ * √((r₀:ℝ)^(b+b')))) γ τ 1
          (fun j ω => Matrix.of (insertion Λ P (arrange π (twinStep time (X ω) (Y ω) (W ω) j))))
          (fun ω => α ω * β ω * B₀ ω) := by
  obtain ⟨D,hD,h⟩ := twin_segment_any hA b b'
  refine ⟨D,hD,fun {Ω V O C} _ _ _ _ _ _ _ {T K Λ n r₀ m G fixed θ E γ} hΛ hr hθ hθ1 hE hγ
    π P _ time {X Y W α β B₀} hX hY hW hw τ => ?_⟩
  let F (j : ℕ) (ω : Ω) : Matrix (Full V (b+b') n) C ℝ :=
    Matrix.of (insertion Λ P (arrange π (twinStep time (X ω) (Y ω) (W ω) j)))
  choose B g₀ g₁ g₂ using fun ω => (hw ω).gain
  have h₁ (ω : Ω) (J : Finset ℕ) (hJ : ∀ j ∈ J, j < K) {x : ℝ} (hx : 0 ≤ x)
      (hxf : x ≤ α ω * β ω * B₀ ω) (hc : (prefixCosting C).le
        (twinTable time (within time J (X ω)) (within time J (Y ω)) (W ω)) x) := by
    have h₂ := h hΛ hr π P time (hX.bounded ω) (hY.bounded ω) (hw ω).level hθ hθ1 hE (B ω) (g₀ ω) (g₁ ω) (g₂ ω)
      J hJ hx hxf hc
    rw [← mul_assoc D] at h₂
    exact h₂
  have hB (ω : Ω) := (hw ω).nonneg
  have h₂ (ω : Ω) (J : Finset ℕ) (hJ : ∀ j ∈ J, j < K) := by
    have h₃ := mul_le_mul ((norm_within_le time J _).trans (hX.bounded ω))
      ((norm_within_le time J _).trans (hY.bounded ω)) (norm_nonneg _ _) (hX.nonneg ω)
    exact h₁ ω J hJ (mul_nonneg (mul_nonneg (norm_nonneg _ _) (norm_nonneg _ _)) (hB ω))
      (mul_le_mul_of_nonneg_right h₃ (hB ω)) ((prefixCosting C).mono (le_of_eq (by ring))
        (cost_twin_free _ _ _ _ (hB ω) (hw ω).bounded))
  rcases hX.split with h₃ | h₃
  · rcases hY.split with h₄ | h₄
    · let x (j : ℕ) (ω : Ω) := density time (X ω) (Y ω) (W ω) j
      have h₅ (ω : Ω) := sum_density_le time (h₃ ω) (h₄ ω) (hB ω) (hw ω).bounded
      have h₆ (j : ℕ) (ω : Ω) : 0 ≤ x j ω := density_nonneg _ _ _ _ _
      refine paid_density (F := F) hγ h₆ (fun _ hj => adapted_density hX.adapted hY.adapted hW hj)
        (fun ω => h₅ ω _) fun ω J hJ => ?_
      exact h₁ ω J hJ (sum_nonneg fun j _ => h₆ j ω) (h₅ ω J) (cost_twin_density _ _ _ _ _)
    · exact (paid_static (F := F) hY hX h₄ hB fun ω J hJ => by
        rw [mul_comm (β ω),mul_comm (norm 4 (within time J (Y ω)))]
        exact h₂ ω J hJ).congr (fun _ _ _ => rfl) fun ω => le_of_eq (by rw [mul_comm (β ω)])
  · exact paid_static (F := F) hX hY h₃ hB h₂

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut
end
