module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Loss.Subwindow

/-! Two opposite magnetic labels in the same empirical window.
Normalize by the square of its cardinality only after removing
the field from each exchanged ordinary pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open NonGaussian NonGaussian.Bridge
open scoped ENNReal

namespace Loss

variable {V E α : Type} [Fintype V] [Fintype E] [DecidableEq V] (g : Bridge.Graph V E)
    (S : Finset V) {t : ℝ} (ht : 0 ≤ t) {q r : Option V → ℝ}
    (T : Finset α) (P : α → V) {f : ℝ}

theorem erase_damage (q r : Option V → ℝ) :
    damage (ghost g S ht) (erase*q) T (some ∘ P) (erase*r) =
      damage g (q ∘ some) T P (r ∘ some) := by
  simp only [damage,Function.comp_apply,response_erase]

theorem physical (hq : 0 ≤ q) (a : V)
    (hm : ∀ i ∈ T, response (ghost g S ht) q (some (P i)) none ≤ f) :
    (incurred (ghost g S ht) q T (some ∘ P) (some a) none).toReal ≤
      T.card * f * ∑ i ∈ T, response g (q ∘ some) a (P i) := by
  have hu : ∀ i : Option V, i ≠ none → erase i = 1 := by
    rintro (_|y) h
    · exact (h rfl).elim
    rfl
  have h := incurred_le (ghost g S ht) T (some ∘ P) hq erase_nonneg erase_le hu
    (some a) hm
  simpa only [Function.comp_apply,response_erase] using h

theorem window (hq : 0 ≤ q) (a : V) (hn : 0 < (T.card:ℝ))
    (hm : ∀ i ∈ T, response (ghost g S ht) q (some (P i)) none ≤ f) :
    (incurred (ghost g S ht) q T (some ∘ P) (some a) none).toReal / (T.card:ℝ)^2 ≤
      f * ((∑ i ∈ T, response g (q ∘ some) a (P i)) / T.card) := by
  refine (div_le_div_of_nonneg_right (physical g S ht T P hq a hm) (sq_nonneg _)).trans_eq ?_
  field_simp

theorem physical_remove (hq : 0 ≤ q) (hb : 0 < q none)
    (hr : 0 ≤ r) (hR : r ≤ q) (he : r none = q none)
    {D : Finset α} (hD : D ⊆ T) (hn : 0 < (D.card:ℝ))
    (hf : ∀ i ∈ D, response (ghost g S ht) q (some (P i)) none ≤ f)
    {Z : ℝ} (hd : damage (ghost g S ht) q T (some ∘ P) r ≤ (D.card:ℝ)^2 * Z) :
    damage g (q ∘ some) D P (r ∘ some) / (D.card:ℝ)^2 ≤ Z + f^2 / q none := by
  have hu : ∀ i : Option V, i ≠ none → erase i = 1 := by
    rintro (_|y) h
    · exact (h rfl).elim
    rfl
  rw [← erase_damage g S ht D P]
  exact mean_remove _ _ hq erase_nonneg erase_le hu hb hr hR he hD hf hd hn

end Loss
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
