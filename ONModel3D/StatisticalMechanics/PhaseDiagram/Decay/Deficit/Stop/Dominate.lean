module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Deduct
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Past

/-! The current pair tables and their losses, bounded by the start and by one matrix above the
noise and the drift, positive/controller.md, the section on domination and absorption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Finset Matrix

variable {n X : Type} [Fintype n] [DecidableEq n] {e : n → ℕ} {c : n → ℝ} {p : n → X}
  {G P Λ : ℕ → X → X → ℝ}

omit [Fintype n] in
theorem cut_mono [Fintype n] {A B : Matrix n n ℝ} (h : Below A B) (s : ℕ) :
    Below (cut e s A) (cut e s B) := by
  rw [Below,← cut_sub,cut_eq]
  exact h.conjTranspose_mul_mul_same (stay e s)

/-- One matrix above all the cuts of a positive matrix. -/
theorem exists_cut : ∃ C > 0, ∀ {n : Type} [Fintype n] [DecidableEq n] (e : n → ℕ) (K : ℕ),
    (∀ a, e a ≤ K) → ∀ U : Matrix n n ℝ, U.PosSemidef → ∃ D : Matrix n n ℝ, D.PosSemidef ∧
      norm 4 D ≤ C * norm 4 U ∧ ∀ s ≤ K, Below (cut e s U) D := by
  obtain ⟨C,hC,h⟩ := exists_past (q := 4) (by norm_num)
  refine ⟨C,hC,fun {n} _ _ e K he U hU => ?_⟩
  obtain ⟨D,hD,h₁,h₂⟩ := h (fun a => K - e a) hU
  refine ⟨D,hD,h₁,fun s hs => ?_⟩
  have h₃ : past (fun a => K - e a) (K - s) = stay e s := by
    rw [past,stay]
    congr 1
    funext a
    have h₄ := he a
    have h₅ : K - e a ≤ K - s ↔ s ≤ e a := by omega
    simp only [h₅]
  have h₄ := h₂ (K-s)
  rw [h₃] at h₄
  rw [cut_eq]
  have h₅ : (stay e s)ᵀ = stay e s := by rw [stay,diagonal_transpose]
  rwa [h₅]

/-- The current tables and the losses. The matrix `C` lies above the sum of the changes without
the losses, at all times. -/
theorem table_bound : ∃ B > 0, ∀ {n X : Type} [Fintype n] [DecidableEq n] (e : n → ℕ) (c : n → ℝ)
    (p : n → X) (G P Λ : ℕ → X → X → ℝ) (K : ℕ), (∀ a, e a ≤ K) → (∀ k, Kernel (G k)) →
    (∀ k, Kernel (Λ k)) → (∀ k < K, ∀ x y, G (k+1) x y - G k x y = P k x y - Λ k x y) →
    ∀ C : Matrix n n ℝ, C.PosSemidef →
      (∀ s ≤ K, Below (∑ k ∈ range s, lift e c p k (P k)) C) →
      norm 4 (∑ k ∈ range K, lift e c p k (Λ k)) ≤ B * (norm 4 (frozen e c p G 0) + norm 4 C) ∧
      ∃ D : Matrix n n ℝ, D.PosSemidef ∧
        norm 4 D ≤ B * (norm 4 (frozen e c p G 0) + norm 4 C) ∧
        ∀ s ≤ K, Below (cut e s (frozen e c p G s)) D := by
  obtain ⟨B,hB,h⟩ := exists_cut
  refine ⟨8 + B,by positivity,fun {n X} _ _ e c p G P Λ K he hG hΛ hs C hC hP => ?_⟩
  have h₀ : (frozen e c p G 0).PosSemidef := by
    have h₁ := frozen_cut_pos (e := e) (c := c) (p := p) hG 0
    rwa [cut_eq_self fun _ _ _ => ⟨Nat.zero_le _,Nat.zero_le _⟩] at h₁
  have hU := h₀.add hC
  have hb (s : ℕ) (hs' : s ≤ K) : Below (cut e s (frozen e c p G 0 +
      ∑ k ∈ range s, lift e c p k (P k))) (cut e s (frozen e c p G 0 + C)) := by
    refine cut_mono ?_ s
    have h₁ := hP s hs'
    rw [Below] at h₁ ⊢
    rwa [add_sub_add_left_eq_sub]
  have hn := norm_add_le (p := 4) (by norm_num) (frozen e c p G 0) C
  have hn0 : 0 ≤ norm 4 (frozen e c p G 0) + norm 4 C :=
    add_nonneg (norm_nonneg _ _) (norm_nonneg _ _)
  refine ⟨?_,?_⟩
  · refine (loss_norm_le hG hΛ hs hU hb).trans ?_
    nlinarith
  · obtain ⟨D,hD,h₁,h₂⟩ := h e K he _ hU
    refine ⟨D,hD,?_,fun s hs' => ?_⟩
    · refine h₁.trans ?_
      nlinarith
    · refine Below.trans ?_ (h₂ s hs')
      refine Below.trans ?_ (hb s hs')
      rw [frozen_eq hs hs']
      refine cut_mono ?_ s
      rw [Below,sub_sub_cancel]
      exact posSemidef_sum _ fun k _ => lift_pos (hΛ k) k

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
