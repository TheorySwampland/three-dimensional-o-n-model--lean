module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric.Contraction
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric.Average
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric.Count

/-! The square norm of the symmetrized tensor power of a table with at most three
slots, non-gaussianity/slow/stitch.md (8), with an explicit constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric

open Finset

open Tensor

variable {I ρ V : Type} [Fintype I] [DecidableEq I] [Fintype ρ] [DecidableEq ρ]
  [Fintype V] [DecidableEq V]

/-- Permutations of the factors in every slot except `a₀`. -/
def spread (a₀ : ρ) (τ : {a // a ≠ a₀} → Equiv.Perm I) (a : ρ) : Equiv.Perm I :=
  if h : a = a₀ then 1 else τ ⟨a, h⟩

/-- The action of slotwise permutations on the slots of a tensor power. -/
def slotwise (a₀ : ρ) : ({a // a ≠ a₀} → Equiv.Perm I) →* Equiv.Perm (I × ρ) where
  toFun τ := Equiv.prodCongrLeft (spread a₀ τ)
  map_one' := by
    ext ⟨i, a⟩ <;> by_cases h : a = a₀ <;> simp [spread, h]
  map_mul' τ τ' := by
    ext ⟨i, a⟩ <;> by_cases h : a = a₀ <;> simp [spread, h]

/-- The contraction with one fixed slot is bounded factor by factor. -/
theorem abs_contraction_spread_le (card : Fintype.card ρ ≤ 3) {A : (ρ → V) → ℝ} {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hA : square A ≤ M) (op : ∀ a, OpBound a A δ) (a₀ : ρ)
    (τ : {a // a ≠ a₀} → Equiv.Perm I) :
    |contraction A (spread a₀ τ)| ≤ ∏ i, (if ∃ b, τ b i ≠ i then δ * M else M ^ 2) := by
  refine (abs_contraction_le A _).trans
    (prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun i _ => ?_)
  have total : ∑ x, A x ^ 2 ≤ M ^ 2 := by
    rw [← square_sq]; exact pow_le_pow_left₀ (square_nonneg A) hA 2
  split_ifs with h
  · obtain ⟨⟨b, hb⟩, hi⟩ := h
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    refine (gram_square_le card hδ op (fun a => spread a₀ τ a i ≠ i)
      ⟨b, by simpa [spread, hb] using hi⟩ ⟨a₀, by simp [spread]⟩).trans ?_
    rw [mul_pow]; gcongr
  · have none (a : ρ) : ¬spread a₀ τ a i ≠ i := by
      by_cases c : a = a₀
      · simp [spread, c]
      · intro n; exact h ⟨⟨a, c⟩, by simpa [spread, c] using n⟩
    have : IsEmpty {a // spread a₀ τ a i ≠ i} := ⟨fun a => none a.1 a.2⟩
    simp_rw [gram_empty _ none A]
    rw [Fintype.sum_unique, Fintype.sum_unique, Real.sqrt_sq (sum_nonneg fun _ _ => sq_nonneg _)]
    exact total

/-- The symmetrized tensor power, for all sizes of the operator bound. -/
theorem symmetrize_power_sq_le (card : Fintype.card ρ ≤ 3) {A : (ρ → V) → ℝ} {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hA : square A ≤ M) (op : ∀ a, OpBound a A δ) (a₀ : ρ) :
    square (symmetrize (power (I := I) A)) ^ 2 ≤
      (M ^ 2 + (Fintype.card I : ℝ) ^ (Fintype.card ρ - 1) * (δ * M)) ^ Fintype.card I /
        ((Fintype.card I).factorial : ℝ) ^ (Fintype.card ρ - 1) := by
  refine (symmetrize_square_le_average (slotwise a₀) (power (I := I) A)).trans ?_
  have hc : Fintype.card {a // a ≠ a₀} = Fintype.card ρ - 1 := by
    simp [Fintype.card_subtype_compl]
  rw [Fintype.card_fun, Fintype.card_perm, hc, Nat.cast_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (sum_le_sum fun τ _ => abs_contraction_spread_le (I := I) card hM hδ hA op a₀ τ).trans ?_
  have := sum_moved_le (I := I) (J := {a // a ≠ a₀}) (sq_nonneg M) (mul_nonneg hδ hM)
  rwa [hc] at this

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric
end
