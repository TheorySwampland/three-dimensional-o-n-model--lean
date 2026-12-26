module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Class

/-! The sum over a product of cubes with independent centers for all the labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price

open Finset

open Cumulant.Count (Index position position_injective)
open Table.Position (energy position_sum)

theorem index_size {ι : Type} [Fintype ι] {n : ℕ} {C : ℝ}
    (hd : Fintype.card ι ≤ n) (hn : 1 ≤ n) (hc : 1 ≤ C) :
    C * (1 + Fintype.card (Index ι)) ≤ (12 * C * n)^2 := by
  have e : (Fintype.card (Index ι):ℝ) = 9 * (Fintype.card ι:ℝ)^2 + 2 * Fintype.card ι := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    push_cast
    ring
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (Fintype.card ι:ℝ) ≤ n := by exact_mod_cast hd
  have h₃ : 1 + (9 * (Fintype.card ι:ℝ)^2 + 2 * Fintype.card ι) ≤ 12 * (n:ℝ)^2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  rw [e]
  calc _ ≤ C * (12 * (n:ℝ)^2) := mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans hc)
    _ = (12*C) * (n:ℝ)^2 := by ring
    _ ≤ (12*C)^2 * (n:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) two_ne_zero) (sq_nonneg _)
    _ = _ := (mul_pow _ _ _).symm

/-- One center per site. The indexed set of constraints can have arbitrary affine offsets. -/
theorem table_sum {α K : ℝ} (ha : 0 ≤ α) (ha' : α < 1) (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ L : ℝ, 1 ≤ L → ∀ (ι : Type) [Fintype ι],
      Fintype.card ι ≤ n → ∀ (ℓ : Index ι → ι × Fin 3 → ℤ) (c : Index ι → ℝ)
        (o : ι → Site) (X : Finset (ι → Site)),
        (∀ x ∈ X, ∀ i a, |(x i a : ℝ) - o i a| ≤ K*L) →
          ∑ x ∈ X, Real.exp (α * energy ℓ c L (position x)) ≤
            (C*n)^(6*Fintype.card ι) * L^(3*Fintype.card ι) := by
  classical
  obtain ⟨C,hc,h⟩ := position_sum ha ha' hK
  refine ⟨12*C,by linarith,fun n hn L hl ι _ hd ℓ c o X hx => ?_⟩
  rw [← sum_image (s := X) (g := position) (f := fun y => Real.exp (α * energy ℓ c L y))
    position_injective.injOn]
  have h₁ := h (ι × Fin 3) (Index ι) ℓ c (position o) L hl (X.image position) fun y hy p => by
    obtain ⟨x,hx',rfl⟩ := mem_image.1 hy
    exact hx x hx' p.1 p.2
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm _ 3] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact (pow_le_pow_left₀ (by positivity) (index_size hd hn hc) _).trans_eq
    (by rw [← pow_mul, ← mul_assoc]; norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price
end
