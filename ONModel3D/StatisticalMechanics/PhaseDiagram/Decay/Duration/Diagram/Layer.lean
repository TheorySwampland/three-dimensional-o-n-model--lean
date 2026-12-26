module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Hat

/-! The uniform upper modulus for the finite sum of random hats. Every layer uses at most
twelve coefficients in the difference at two points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Finset
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)

variable {L : ℝ} {p q : Space} {T : Finset Tile} {ξ : T → ℝ}

def neighbors (p q : Space) (k : ℕ) (i : Fin 3) : Finset Tile :=
  {(k, i, ⌊4 ^ k * p i⌋), (k, i, ⌊4 ^ k * p i⌋ + 1),
    (k, i, ⌊4 ^ k * q i⌋), (k, i, ⌊4 ^ k * q i⌋ + 1)}

theorem mem_neighbors {t : Tile} (h : hat p t ≠ hat q t) :
    t ∈ neighbors p q t.1 t.2.1 := by
  obtain ⟨k, i, j⟩ := t
  have h1 : tent (4 ^ k * p i) j ≠ 0 ∨ tent (4 ^ k * q i) j ≠ 0 := by
    by_contra! h1
    exact h (by simp [hat, h1])
  rcases h1 with hp | hq
  · rcases tent_ne_zero hp with h | h <;> simp [neighbors, h]
  · rcases tent_ne_zero hq with h | h <;> simp [neighbors, h]

theorem layer_card (S : Finset T) (k : ℕ) (hk : ∀ t ∈ S, t.val.1 = k)
    (h : ∀ t ∈ S, hat p t.val ≠ hat q t.val) : S.card ≤ 12 := by
  refine le_trans (b := (univ.biUnion (neighbors p q k)).card)
    (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn) ?_
  · intro t ht
    rw [← hk t ht]
    exact mem_biUnion.mpr ⟨_, mem_univ _, mem_neighbors (h t ht)⟩
  · refine card_biUnion_le.trans (le_trans (b := ∑ _i : Fin 3, 4) ?_ ?_)
    · exact sum_le_sum fun _ _ => card_le_four
    · simp

theorem layer_le (hξ : ∀ t, |ξ t| ≤ 1) (p q : Space) (k : ℕ) :
    ∑ t : T with t.val.1 = k, |ξ t * (hat p t.val - hat q t.val)| ≤
      12 * modulus ‖p - q‖ k := by
  let U := univ.filter (fun t : T => t.val.1 = k)
  let S := U.filter (fun t => hat p t.val ≠ hat q t.val)
  have hk (t) (ht : t ∈ S) : t.val.1 = k := (mem_filter.mp (mem_filter.mp ht).1).2
  have hS := layer_card S k hk (p := p) (q := q) fun _ h => (mem_filter.mp h).2
  rw [← sum_subset (show S ⊆ U from filter_subset _ _) (fun t ht ht' => ?_)]
  · refine (sum_le_card_nsmul _ _ (modulus ‖p - q‖ k) fun t ht => ?_).trans ?_
    · rw [abs_mul, ← hk t ht]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hξ t)).trans (hat_sub _ _ _)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (modulus_nonneg (norm_nonneg _) k)
  · have he : hat p t.val = hat q t.val := by
      by_contra h
      exact ht' (mem_filter.mpr ⟨ht, h⟩)
    rw [he, sub_self, mul_zero, abs_zero]

/-- The function interpolated from the chosen coefficients. -/
def field (ξ : T → ℝ) (p : Space) := ∑ t, ξ t * hat p t.val

theorem field_sub (ξ : T → ℝ) (p q : Space) :
    field ξ p - field ξ q = ∑ t, ξ t * (hat p t.val - hat q t.val) := by
  simp only [field, mul_sub, sum_sub_distrib]

theorem field_bound (hξ : ∀ t, |ξ t| ≤ 1) (hL : 1 ≤ L) (hd : ‖p - q‖ ≤ L) :
    |field ξ p - field ξ q| ≤ 12 * (4 * L + 2) * √‖p - q‖ := by
  by_cases hp : p = q
  · simp [hp]
  have hd0 := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  let J := univ.image fun t : T => t.val.1
  have hJ : ∀ t ∈ univ, (fun t : T => t.val.1) t ∈ J := fun t ht => mem_image_of_mem _ ht
  rw [field_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_fiberwise_of_maps_to hJ, mul_assoc]
  refine (sum_le_sum (fun k _ => layer_le hξ p q k)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (modulus_sum hL hd0 hd J) (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
