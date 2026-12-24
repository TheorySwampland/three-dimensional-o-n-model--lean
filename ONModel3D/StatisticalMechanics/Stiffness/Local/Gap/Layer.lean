module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Gap.Slope
import Mathlib.Tactic.Linarith

/-! Summation by parts along one coordinate of the grid. The boundary terms live on
two layers, which hold the fraction `2/(n+2)` of all grid points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap

open scoped Classical

variable {V : Type} [Fintype V] {n : ℕ} {U Φ : (V → Fin (n + 2)) → ℝ} {B : ℝ}

/-- The number of grid points. -/
def size (V : Type) [Fintype V] (n : ℕ) : ℝ := (n + 2 : ℝ) ^ Fintype.card V

theorem size_pos (V : Type) [Fintype V] (n : ℕ) : 0 < size V n := by
  unfold size
  positivity

theorem card_grid (V : Type) [Fintype V] (n : ℕ) :
    (Fintype.card (V → Fin (n + 2)) : ℝ) = size V n := by
  rw [Fintype.card_fun, Fintype.card_fin, size]
  push_cast
  rfl

theorem card_layer (i : V) (a : Fin (n + 2)) :
    ((Finset.univ.filter fun u : V → Fin (n + 2) => u i = a).card : ℝ) = size V n / (n + 2) := by
  rw [eq_div_iff (by positivity), ← card_grid, ← Finset.sum_boole]
  let e := Equiv.funSplitAt i (Fin (n + 2))
  have h (p : Fin (n + 2) × ({j // j ≠ i} → Fin (n + 2))) : e.symm p i = p.1 := by
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  have h1 : ∑ b : Fin (n + 2), (if b = a then (1 : ℝ) else 0) = 1 := by simp
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.card_congr e, Fintype.card_prod]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
  rw [← Finset.mul_sum, h1]
  push_cast
  ring

theorem abs_sum_layer_le {p : (V → Fin (n + 2)) → Prop} (i : V) (a : Fin (n + 2))
    (hp : ∀ u, p u ↔ u i = a) {f : (V → Fin (n + 2)) → ℝ} (hf : ∀ u, |f u| ≤ B) :
    |∑ u with p u, f u| ≤ B * (size V n / (n + 2)) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun u _ => hf u).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.filter_congr fun u _ => hp u, card_layer]

omit [Fintype V] in
theorem isMin_iff (i : V) (u : V → Fin (n + 2)) : IsMin (u i) ↔ u i = 0 := isMin_iff_eq_bot

omit [Fintype V] in
theorem isMax_iff (i : V) (u : V → Fin (n + 2)) : IsMax (u i) ↔ u i = Fin.last (n + 1) :=
  isMax_iff_eq_top

/-- The total increment of a bounded function along one coordinate. -/
theorem sum_increment_le (i : V) (hB : ∀ u, |U u| ≤ B) :
    (n + 1 : ℝ) * ∑ u, (U (up i u) - U u) ≤ 2 * B * size V n := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB fun _ => 0)
  rw [sum_increment]
  have h1 := (abs_le.mp (abs_sum_layer_le i _ (isMax_iff i) hB)).2
  have h2 := (abs_le.mp (abs_sum_layer_le i _ (isMin_iff i) hB)).1
  have h3 : (n + 1 : ℝ) * (size V n / (n + 2)) ≤ size V n := by
    have := size_pos V n
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hB0
  have h5 : (0 : ℝ) < n + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h5.le, mul_le_mul_of_nonneg_left h2 h5.le]

/-- Summation by parts against a function that vanishes at both ends. -/
theorem sum_by_parts (i : V) (h0 : ∀ u, IsMin (u i) ∨ IsMax (u i) → Φ u = 0) :
    ∑ u, (U (up i u) - U u) * Φ u = -∑ u, U u * (Φ u - Φ (down i u)) := by
  have h1 := sum_up i (Ψ := fun x y => U y * (Φ x - Φ y)) fun x => by simp
  have h2 := sum_increment i fun u => U u * Φ u
  have e1 : ∑ u with IsMax (u i), U u * Φ u = 0 := Finset.sum_eq_zero fun u hu => by
    rw [h0 u (.inr (Finset.mem_filter.mp hu).2), mul_zero]
  have e2 : ∑ u with IsMin (u i), U u * Φ u = 0 := Finset.sum_eq_zero fun u hu => by
    rw [h0 u (.inl (Finset.mem_filter.mp hu).2), mul_zero]
  rw [e1, e2, sub_zero] at h2
  have h3 : ∑ u, (U (up i u) - U u) * Φ u = ∑ u, U (up i u) * (Φ u - Φ (up i u)) +
      ∑ u, (U (up i u) * Φ (up i u) - U u * Φ u) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [h3, h1, h2, add_zero, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun u _ => by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap
end
