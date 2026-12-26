module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Layout

/-! Counting depths using the dyadic separation of the layers, deficit-mirror.md, L4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror

open Finset

variable {B f g W R k K : ℕ} {ε b s : ℝ} {A : Layout B f}

theorem depth_count {w : Fin B → ℕ}
    (h : ∀ i j, i ≠ j → 2 * w i ≤ w j ∨ 2 * w j ≤ w i)
    (D : Finset (Fin B)) (hne : D.Nonempty) (hd : ∀ i ∈ D, g ≤ w i ∧ w i ≤ W) :
    2 ^ #D * g ≤ 2 * W := by
  induction D using Finset.strongInduction generalizing W with
  | H D ih =>
    obtain ⟨i, hi, hm⟩ := exists_max_image D w hne
    have he := hd i hi
    rw [← card_erase_add_one hi, pow_succ', mul_assoc]
    refine Nat.mul_le_mul_left 2 ?_
    rcases (D.erase i).eq_empty_or_nonempty with hem | hne'
    · rw [hem, card_empty, pow_zero, one_mul]
      omega
    · have ht : ∀ j ∈ D.erase i, g ≤ w j ∧ w j ≤ w i / 2 := by
        intro j hj
        obtain ⟨hne, hj⟩ := mem_erase.1 hj
        have h₁ := h j i hne
        have h₂ := hm j hj
        exact ⟨(hd j hj).1, by omega⟩
      exact (ih _ (erase_ssubset hi) hne' ht).trans (by omega)

theorem Layout.Good.depth_pow (h : A.Good g W R k K ε b) (hg : 1 ≤ g)
    {X : ℝ} (hX : 1 ≤ X) (hs : 0 ≤ s) (hgap : (W:ℝ) * X ^ (-s) ≤ g) :
    (2:ℝ) ^ B ≤ 2 * X ^ s := by
  have h₀ := Real.one_le_rpow hX hs
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · rw [pow_zero]
    linarith
  have hn : (univ : Finset (Fin B)).Nonempty := ⟨⟨0,hB⟩,mem_univ _⟩
  have h₁ := depth_count h.layers.apart univ hn fun i _ => h.layers.depth i
  rw [card_univ, Fintype.card_fin] at h₁
  have h₂ : (2:ℝ)^B * g ≤ 2 * (W:ℝ) := by exact_mod_cast h₁
  rw [Real.rpow_neg (zero_le_one.trans hX), ← div_eq_mul_inv,
    div_le_iff₀ (zero_lt_one.trans_le h₀)] at hgap
  have hgp : (0:ℝ) < g := by exact_mod_cast hg
  exact le_of_mul_le_mul_right (h₂.trans ((mul_le_mul_of_nonneg_left hgap
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))) hgp

/-- Loss per free choice of a layer. -/
def layerCost (s ε : ℝ) := 1 + s / (ε * Real.log 2)

theorem layerCost_ge (hs : 0 ≤ s) (he : 0 < ε) : 1 ≤ layerCost s ε := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  exact le_add_of_nonneg_right (by positivity)

theorem Layout.Good.layers_le (h : A.Good g W R k K ε b) (hg : 1 ≤ g)
    {X : ℝ} (hX : 1 ≤ X) (hs : 0 ≤ s) (he : 0 < ε) (hgap : (W:ℝ) * X ^ (-s) ≤ g) :
    (B:ℝ) ≤ layerCost s ε * X ^ ε := by
  have hx := zero_lt_one.trans_le hX
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h₁ := Real.log_le_log (by positivity) (h.depth_pow hg hX hs hgap)
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx] at h₁
  apply le_of_mul_le_mul_right _ hl
  calc (B:ℝ) * Real.log 2 ≤ Real.log 2 + s * Real.log X := h₁
    _ ≤ X ^ ε * Real.log 2 + s * (X ^ ε / ε) :=
      add_le_add (le_mul_of_one_le_left hl.le (Real.one_le_rpow hX he.le))
        (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hx.le he) hs)
    _ = _ := by unfold layerCost; field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror
end
