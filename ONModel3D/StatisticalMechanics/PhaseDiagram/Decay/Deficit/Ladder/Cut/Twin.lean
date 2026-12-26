module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut.Drift
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! The product of two low tables with the current tables as a term with segments. One of the
two low tables is square summable, or has small fourth sums over the fixed division. See
positive/insert.md (8), (9), the second kind of cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut

open Matrix Finset Schatten
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

section Scalar

variable {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω} {K : ℕ} {O D : Type} [Fintype O] [Fintype D]
  [DecidableEq D]

omit [Fintype O] [Fintype D] [DecidableEq D] in
theorem within_smul (time : O → ℕ) (J : Finset ℕ) (a : ℝ) (X : Matrix O D ℝ) :
    within time J (a • X) = a • within time J X := by
  refine Matrix.ext fun o x => ?_
  simp only [within, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem norm_smul_within (time : O → ℕ) (J : Finset ℕ) {a : ℝ} (ha : 0 ≤ a) (X : Matrix O D ℝ) :
    norm 4 (within time J (a • X)) = a * norm 4 (within time J X) := by
  rw [within_smul, Schatten.norm_smul (by norm_num), abs_of_nonneg ha]

omit [Fintype O] [Fintype D] [DecidableEq D] in
theorem Adapted.smul {time : O → ℕ} {X : Ω → Matrix O D ℝ} (h : Adapted T K time X) (a : ℝ) :
    Adapted T K time fun ω => a • X ω := fun j hj => by
  have h1 := (h j hj).comp fun Z => a • Z
  simp only [within_smul]
  exact h1

end Scalar

/-- The product of two low tables with the current tables is a term for any permutation
of the new slots. -/
theorem twin_term_perm {A : ℝ} (hA : 1 ≤ A) (b b' : ℕ) [NeZero b] [NeZero (b+b')] : ∃ D, 0 < D ∧
    ∀ {Ω V O C : Type} [Fintype Ω] [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] [Fintype C]
      [DecidableEq C] {T : Schatten.Tree Ω} {K : ℕ} {Λ : Scale V} {n r₀ m : ℕ} {G : ℕ → ℕ}
      {fixed : ∀ M, ℕ → Fin (G M)} {θ E γ : ℝ}, Λ.A = A → Ranks Λ (b+b') n r₀ m → 0 ≤ θ → θ ≤ 1 →
      (((b+b' : ℕ):ℝ)+3)/2 ≤ θ * E → γ ≤ 1/3 →
      ∀ (π : Equiv.Perm (Fin (b+b'))) (P : ∀ k, Pick (b+b') k → Prop) [∀ k, DecidablePred (P k)]
        (time : O → ℕ) {X : Ω → Matrix O (Fin b → V) ℝ} {L : Ω → Matrix O (Fin b' → V) ℝ}
        {W : Ω → O → Matrix (Old V n) C ℝ} {α β : Ω → ℝ} {B₀ : ℝ}, Adapted T K time X →
        Adapted T K time L → (∀ ω, norm 4 (X ω) ≤ α ω) → (∀ ω, norm 4 (L ω) ≤ β ω) → 0 ≤ B₀ →
        (∀ ω o, norm 4 (W ω o) ≤ B₀) → (∀ ω, Level fun o => W ω o) →
        (∀ ω, ∃ B : ∀ i, Fin 2 → Fin (Λ.T / width Λ (r₀*2^i) + 4) → ℝ,
          (∀ i < m, ∀ s o t, norm 4 (rowPart (oldLabel Λ (width Λ (r₀*2^i)) s) t (W ω o)) ≤ B i s t) ∧
          (∀ i < m, ∀ s a δ, pairSum Λ (width Λ (r₀*2^i)) (X ω) a δ (B i s) ≤
            α ω * B₀ * decay r₀ i E) ∧
          (∀ i < m, ∀ s a δ, pairSum Λ (width Λ (r₀*2^i)) (L ω) a δ (B i s) ≤
            β ω * B₀ * decay r₀ i E)) →
        ((∀ ω, norm 2 (X ω) ≤ α ω) ∨ (∀ ω, norm 2 (L ω) ≤ β ω) ∨
          (∀ ω M, 0 < M → ∑ t, norm 4 (within time (part K (fixed M) t) (X ω)) ^ 4 ≤
            (α ω * (M:ℝ)^(-(γ/2))) ^ 4) ∨
          ∀ ω M, 0 < M → ∑ t, norm 4 (within time (part K (fixed M) t) (L ω)) ^ 4 ≤
            (β ω * (M:ℝ)^(-(γ/2))) ^ 4) →
        ∃ S : Term T K (Full V (b+b') n) C fixed θ (D * ((Λ.v^(b+b'))⁻¹ * √((r₀:ℝ)^(b+b')))) γ,
          (∀ j ω, S.drift j ω = Matrix.of fun z i =>
            insertion Λ P (arrange π (twinStep time (X ω) (L ω) (W ω) j)) z i) ∧
            ∀ ω, S.full ω = α ω * β ω * B₀ := by
  obtain ⟨D,hD,h⟩ := twin_segment_perm hA b b'
  refine ⟨D,hD,fun {Ω V O C} _ _ _ _ _ _ _ {T K Λ n r₀ m G fixed θ E γ} hΛ hr hθ hθ1 hE hγ π P _ time
    {X L W α β B₀} hX hL hα hβ hB0 hW hs hB hx => ?_⟩
  have hα0 (ω : Ω) := (norm_nonneg 4 (X ω)).trans (hα ω)
  have hβ0 (ω : Ω) := (norm_nonneg 4 (L ω)).trans (hβ ω)
  choose B g₀ g₁ g₂ using hB
  have h1 (ω : Ω) (J : Finset ℕ) (hJ : ∀ j ∈ J, j < K) := by
    have h2 := h hΛ hr π P time (hα ω) (hβ ω) hB0 (hW ω) (hs ω) hθ hθ1 hE (B ω) (g₀ ω) (g₁ ω)
      (g₂ ω) J hJ
    rw [← mul_assoc D] at h2
    exact h2
  have e₁ (ω : Ω) (J : Finset ℕ) : norm 4 (within time J (X ω)) * norm 4 (within time J (L ω)) * B₀ =
      norm 4 (within time J (X ω)) * norm 4 (within time J (B₀ • L ω)) := by
    rw [norm_smul_within time J hB0]; ring
  have e₂ (ω : Ω) (J : Finset ℕ) : norm 4 (within time J (X ω)) * norm 4 (within time J (L ω)) * B₀ =
      norm 4 (within time J (L ω)) * norm 4 (within time J (B₀ • X ω)) := by
    rw [norm_smul_within time J hB0]; ring
  have n₁ (ω : Ω) : norm 4 (B₀ • L ω) ≤ B₀ * β ω := by
    rw [Schatten.norm_smul (by norm_num), abs_of_nonneg hB0]
    exact mul_le_mul_of_nonneg_left (hβ ω) hB0
  have n₂ (ω : Ω) : norm 4 (B₀ • X ω) ≤ B₀ * α ω := by
    rw [Schatten.norm_smul (by norm_num), abs_of_nonneg hB0]
    exact mul_le_mul_of_nonneg_left (hα ω) hB0
  let F : ℕ → Ω → Matrix (Full V (b+b') n) C ℝ := fun j ω => Matrix.of fun z i =>
    insertion Λ P (arrange π (twinStep time (X ω) (L ω) (W ω) j)) z i
  rcases hx with hx | hx | hx | hx
  · exact ⟨adaptedTerm hX (hL.smul B₀) hγ F (fun ω => α ω * β ω * B₀)
      (fun ω => (mul_le_mul (hx ω) (n₁ ω) (norm_nonneg 4 _) (hα0 ω)).trans (le_of_eq (by ring)))
        fun ω J hJ => by rw [← e₁]; exact h1 ω J hJ,fun _ _ => rfl,fun _ => rfl⟩
  · exact ⟨adaptedTerm hL (hX.smul B₀) hγ F (fun ω => α ω * β ω * B₀)
      (fun ω => (mul_le_mul (hx ω) (n₂ ω) (norm_nonneg 4 _) (hβ0 ω)).trans (le_of_eq (by ring)))
        fun ω J hJ => by rw [← e₂]; exact h1 ω J hJ,fun _ _ => rfl,fun _ => rfl⟩
  · exact ⟨fixedTerm (Y := fun ω => B₀ • L ω) hα0 hx F (fun ω => α ω * β ω * B₀)
      (fun ω => (mul_le_mul_of_nonneg_left (n₁ ω) (hα0 ω)).trans (le_of_eq (by ring)))
        fun ω J hJ => by rw [← e₁]; exact h1 ω J hJ,fun _ _ => rfl,fun _ => rfl⟩
  · exact ⟨fixedTerm (Y := fun ω => B₀ • X ω) hβ0 hx F (fun ω => α ω * β ω * B₀)
      (fun ω => (mul_le_mul_of_nonneg_left (n₂ ω) (hβ0 ω)).trans (le_of_eq (by ring)))
        fun ω J hJ => by rw [← e₂]; exact h1 ω J hJ,fun _ _ => rfl,fun _ => rfl⟩

/-- The product of two low tables with the current tables is a term. -/
theorem twin_term {A : ℝ} (hA : 1 ≤ A) (b b' : ℕ) [NeZero b] [NeZero (b+b')] : ∃ D, 0 < D ∧
    ∀ {Ω V O C : Type} [Fintype Ω] [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] [Fintype C]
      [DecidableEq C] {T : Schatten.Tree Ω} {K : ℕ} {Λ : Scale V} {n r₀ m : ℕ} {G : ℕ → ℕ}
      {fixed : ∀ M, ℕ → Fin (G M)} {θ E γ : ℝ}, Λ.A = A → Ranks Λ (b+b') n r₀ m → 0 ≤ θ → θ ≤ 1 →
      (((b+b' : ℕ):ℝ)+3)/2 ≤ θ * E → γ ≤ 1/3 →
      ∀ (P : ∀ k, Pick (b+b') k → Prop) [∀ k, DecidablePred (P k)]
        (time : O → ℕ) {X : Ω → Matrix O (Fin b → V) ℝ} {L : Ω → Matrix O (Fin b' → V) ℝ}
        {W : Ω → O → Matrix (Old V n) C ℝ} {α β : Ω → ℝ} {B₀ : ℝ}, Adapted T K time X →
        Adapted T K time L → (∀ ω, norm 4 (X ω) ≤ α ω) → (∀ ω, norm 4 (L ω) ≤ β ω) → 0 ≤ B₀ →
        (∀ ω o, norm 4 (W ω o) ≤ B₀) → (∀ ω, Level fun o => W ω o) →
        (∀ ω, ∃ B : ∀ i, Fin 2 → Fin (Λ.T / width Λ (r₀*2^i) + 4) → ℝ,
          (∀ i < m, ∀ s o t, norm 4 (rowPart (oldLabel Λ (width Λ (r₀*2^i)) s) t (W ω o)) ≤ B i s t) ∧
          (∀ i < m, ∀ s a δ, pairSum Λ (width Λ (r₀*2^i)) (X ω) a δ (B i s) ≤
            α ω * B₀ * decay r₀ i E) ∧
          (∀ i < m, ∀ s a δ, pairSum Λ (width Λ (r₀*2^i)) (L ω) a δ (B i s) ≤
            β ω * B₀ * decay r₀ i E)) →
        ((∀ ω, norm 2 (X ω) ≤ α ω) ∨ (∀ ω, norm 2 (L ω) ≤ β ω) ∨
          (∀ ω M, 0 < M → ∑ t, norm 4 (within time (part K (fixed M) t) (X ω)) ^ 4 ≤
            (α ω * (M:ℝ)^(-(γ/2))) ^ 4) ∨
          ∀ ω M, 0 < M → ∑ t, norm 4 (within time (part K (fixed M) t) (L ω)) ^ 4 ≤
            (β ω * (M:ℝ)^(-(γ/2))) ^ 4) →
        ∃ S : Term T K (Full V (b+b') n) C fixed θ (D * ((Λ.v^(b+b'))⁻¹ * √((r₀:ℝ)^(b+b')))) γ,
          (∀ j ω, S.drift j ω = Matrix.of fun z i =>
            insertion Λ P (twinStep time (X ω) (L ω) (W ω) j) z i) ∧
            ∀ ω, S.full ω = α ω * β ω * B₀ := by
  obtain ⟨D,hD,h⟩ := twin_term_perm hA b b'
  exact ⟨D,hD,fun {_ _ _ _} _ _ _ _ _ _ _ {_ _ _ _ _ _ _ _ _ _ _} hΛ hr hθ hθ1 hE hγ =>
    h hΛ hr hθ hθ1 hE hγ (Equiv.refl _)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut
end
