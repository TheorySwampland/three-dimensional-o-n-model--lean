module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Observed
import Mathlib.Algebra.Order.Star.Real

/-! Costs of an inserted low tensor with an old row gain. This version is also applicable
to a single step of multiplication in the exact extra-signal correction, where the old
rows may already contain several factors. See positive/insert.md (4), (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Matrix Finset Schatten

theorem same_rows {A : ℝ} (hA : 1 ≤ A) (b : ℕ) [NeZero b] : ∃ D, 0 < D ∧
    ∀ {V O C : Type} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] [Fintype C]
      [DecidableEq C] {Λ : Scale V} {n r₀ m : ℕ}, Λ.A = A → Ranks Λ b n r₀ m →
      ∀ (P : ∀ k, Pick b k → Prop) [∀ k, DecidablePred (P k)] {K : Matrix O (Fin b → V) ℝ}
        {G : O → Matrix (Old V n) C ℝ} {α η : ℝ}, norm 2 K ≤ α → 0 ≤ η →
          Level (fun o => G o) → (∀ o, RowOn Λ r₀ m (G o) η (((b:ℝ)+3)/2)) →
          norm 4 (observed (insertion Λ P (sameTable K G))) ≤
            D * ((Λ.v^b)⁻¹ * √((r₀:ℝ)^b) * (α * η)) := by
  obtain ⟨D,hD,h⟩ := insertion_total hA b
  refine ⟨D,hD,fun {V O C} _ _ _ _ _ _ {Λ n r₀ m} hΛ hr P _ {K G α η} hK hη hs hg => ?_⟩
  have hα := (norm_nonneg 2 _).trans hK
  refine h Λ (schattenCosting O C (p := 4) (by norm_num)) hΛ hr.height_pos hr.first hr.double hr.last
    P (M := sameTable K G) (fun k x y c i => ?_) (mul_nonneg hα hη) ?_ fun i hi a s δ => ?_
  · exact congrArg (_ * ·) (hs i.1 k y c i.2)
  · exact (norm_same_free K G hη fun o => (hg o).1).trans (mul_le_mul_of_nonneg_right hK hη)
  · change norm 4 _ ≤ _
    rw [norm_same]
    have hd := decay_nonneg r₀ i (((b:ℝ)+3)/2)
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (le_trans
      (same_active Λ _ a s δ K G (mul_nonneg hη hd) fun o => (hg o).2 i hi s) ?_)
    rw [mul_assoc α, mul_pow α]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _ _) hK 2) (sq_nonneg _)

theorem other_rows {A : ℝ} (hA : 1 ≤ A) (b : ℕ) [NeZero b] : ∃ D, 0 < D ∧
    ∀ {V O C : Type} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] [Fintype C]
      [DecidableEq C] {Λ : Scale V} {n r₀ m : ℕ}, Λ.A = A → Ranks Λ b n r₀ m →
      ∀ (P : ∀ k, Pick b k → Prop) [∀ k, DecidablePred (P k)] {K : Matrix O (Fin b → V) ℝ}
        {G : O → Matrix (Old V n) C ℝ} {α η : ℝ}, norm 4 K ≤ α → 0 ≤ η →
          Level (fun o => G o) → (∀ o, RowOn Λ r₀ m (G o) η ((b:ℝ)+3)) →
          norm 4 (observed (insertion Λ P (otherTable K fun o => (G o)ᵀ))) ≤
            D * ((Λ.v^b)⁻¹ * √((r₀:ℝ)^b) * (α * η)) := by
  obtain ⟨D,hD,h⟩ := insertion_total hA b
  refine ⟨D,hD,fun {V O C} _ _ _ _ _ _ {Λ n r₀ m} hΛ hr P _ {K G α η} hK hη hs hg => ?_⟩
  have hα := (norm_nonneg 4 _).trans hK
  have hG (o : O) : norm 4 (G o)ᵀ ≤ η := by
    rw [Schatten.norm_transpose (by norm_num)]
    exact (hg o).1
  refine h Λ (schattenCosting Unit (O × C) (p := 4) (by norm_num)) hΛ hr.height_pos hr.first hr.double
    hr.last P (M := otherTable K (fun o => (G o)ᵀ)) (fun k x y c i => ?_)
    (mul_nonneg hα hη) ?_ fun i hi a s δ => ?_
  · exact congrArg (_ * ·) (hs i.2.1 k y c i.2.2)
  · exact (norm_other_free K _ hη hG).trans (mul_le_mul_of_nonneg_right hK hη)
  · change norm 4 _ ≤ _
    rw [norm_other Λ _ a s δ K _ (by norm_num)]
    have hd := decay_nonneg r₀ i ((b:ℝ)+3)
    have h₁ := other_active Λ (width Λ (r₀*2^i)) a s δ K _ hG (mul_nonneg hη hd) fun o t ht => by
      rw [← transpose_rowPart,Schatten.norm_transpose (by norm_num)]
      exact (hg o).2 i hi s t ht
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) (h₁.trans ?_)
    change _ ≤ (α * η * decay r₀ i (((b:ℝ)+3)/2))^4
    have he : decay r₀ i (((b:ℝ)+3)/2)^2 = decay r₀ i ((b:ℝ)+3) := by
      rw [decay_sq,mul_div_cancel₀ _ two_ne_zero]
    rw [← he]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _ _) hK 4)
      (sq_nonneg _)).trans_eq ?_
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
