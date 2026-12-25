module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank.Choice
public import Mathlib.Tactic.Linarith

/-! The constraint rank of the nine directions, positive/rankgraph.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank

open Finset Module

theorem diagonal_det : ∀ n n' : Fin 3, n ≠ n' →
    (minor (diagonal n).1 (diagonal n).2 (diagonal n').1).det ≠ 0 := by
  simp only [Matrix.det_fin_three]
  decide +kernel

theorem diagonal_zero (g : Fin 3 → ℝ) (n : Fin 3)
    (h1 : ∑ c, g c * direction (diagonal n).1 c = 0)
    (h2 : ∑ c, g c * direction (diagonal n).2 c = 0) (c : Fin 3) (hc : n ≠ c) : g c = 0 := by
  rw [Fin.sum_univ_three] at h1 h2
  fin_cases n <;> fin_cases c <;>
    simp [direction, diagonal, integer] at h1 h2 hc ⊢ <;> linarith

namespace Choice

variable {V : Type} [Fintype V] [DecidableEq V] {B H : Finset V} (X : Choice B H)

/-- A function with the support `S` in `B` which is orthogonal to all rows is constant along
the diagonal rows of a coordinate plane, in the coordinates of this plane. -/
theorem orthogonal {S : Finset V} (hS : S ⊆ B) (f : V → Fin 3 → ℝ) (off : ∀ v, v ∉ S → f v = 0)
    (orth : ∀ w ∈ Submodule.span ℝ X.rows, ∑ v, ∑ c, f v c * w v c = 0) (i : V) (hi : i ∈ S)
    (n : Fin 3) (pair : X.partner i (diagonal n).1 = X.partner i (diagonal n).2) (c : Fin 3)
    (hc : n ≠ c) : f (X.partner i (diagonal n).1) c = f i c := by
  have hB := hS hi
  have key : ∀ a, ∑ c, (f i c - f (X.partner i a) c) * direction a c = 0 := by
    intro a
    have h := orth _ (Submodule.subset_span (Or.inl ⟨i, hB, a, rfl⟩))
    rw [sum_eq_add i (X.partner i a) (X.partner_ne i hB a).symm
      (fun v _ hv => by simp [X.row_zero i hB a v hv.1 hv.2]) (by simp) (by simp),
      X.row_self i hB a] at h
    have e : ∑ c, f (X.partner i a) c * X.row i a (X.partner i a) c =
        -∑ c, f (X.partner i a) c * direction a c := by
      by_cases hj : X.partner i a ∈ B
      · rw [X.row_partner i hB a hj]
        simp
      · simp [off _ fun h' => hj (hS h')]
    rw [e] at h
    simp only [sub_mul, sum_sub_distrib]
    linarith
  have h2 := key (diagonal n).2
  rw [← pair] at h2
  have := diagonal_zero (fun c => f i c - f (X.partner i (diagonal n).1) c) n
    (key (diagonal n).1) h2 c hc
  linarith

/-- The rank of the vertices of `B` with three partner groups on the coordinate planes. -/
theorem three_groups {S : Finset V} (hS : S ⊆ B)
    (pair : ∀ i ∈ S, ∀ n, X.partner i (diagonal n).1 = X.partner i (diagonal n).2) :
    9 * #S ≤ 4 * finrank ℝ (Submodule.span ℝ X.rows) := by
  refine plane_bound S _ (fun i n => X.partner i (diagonal n).1)
    (fun i hi n => X.partner_ne i (hS hi) _) ?_ ?_ fun f off orth i hi c n hn =>
      X.orthogonal hS f off orth i hi n (pair i hi n) c hn
  · intro i hi n n' h
    by_contra ne
    have := three_le (diagonal_det n n' ne)
      (S := {a | X.partner i a = X.partner i (diagonal n).1}) rfl (pair i hi n).symm h.symm
    exact absurd (this.trans (X.plane_single i (hS hi) _)) (by norm_num)
  · intro i hi j hj n n' h h'
    by_contra ne
    have := three_le (diagonal_det n n' ne)
      (S := {a | X.partner i a = j ∨ j ∈ B ∧ X.partner j a = i}) (Or.inl h)
      (Or.inl ((pair i hi n).symm.trans h)) (Or.inr ⟨hS hj, h'⟩)
    exact absurd (this.trans (X.plane i (hS hi) j)) (by norm_num)

end Choice

/-- The constraints of `#B` vertices with a partner in each of the nine directions and of `#H`
vertices with a partner in each coordinate have a rank strictly above two for each vertex of the
first kind. -/
theorem rank_pair {V : Type} [Fintype V] [DecidableEq V] {B H : Finset V} (X : Choice B H) :
    (2 + 1/200) * (#B : ℝ) + (1 + 1/10) * (#H : ℝ) ≤ finrank ℝ (Submodule.span ℝ X.rows) := by
  classical
  let m : V → ℝ := fun i => average (fun A => front (X.partner i) A) (univ.image (X.partner i))
  let S := {i ∈ B | ¬ 31/15 ≤ m i}
  have hS : S ⊆ B := filter_subset _ _
  have dich : ∀ i ∈ S, 2 ≤ m i ∧
      ∀ n, X.partner i (diagonal n).1 = X.partner i (diagonal n).2 := fun i hi => by
    obtain ⟨hB, h⟩ := mem_filter.mp hi
    exact (vertex_bound (X.partner i) (X.plane_single i hB)).resolve_left h
  have three : (9:ℝ) * #S ≤ 4 * finrank ℝ (Submodule.span ℝ X.rows) := by
    exact_mod_cast X.three_groups hS fun i hi => (dich i hi).2
  have total := X.sum_bound
  have low : ∑ i ∈ B, X.bound i (univ.erase i) + ∑ i ∈ H, X.bound i (univ.erase i) ≤
      ∑ i, X.bound i (univ.erase i) := by
    rw [← sum_union X.disjoint]
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ hi => ?_
    rw [mem_union, not_or] at hi
    rw [Choice.bound, ite_eq_right hi.1, ite_eq_right hi.2]
  have hH : ∑ i ∈ H, X.bound i (univ.erase i) = 3/2 * #H := by
    rw [sum_congr rfl X.bound_axis, sum_const, nsmul_eq_mul, mul_comm]
  have hB : 31/15 * (#B : ℝ) - 1/15 * #S ≤ ∑ i ∈ B, X.bound i (univ.erase i) := by
    have e : ∀ i ∈ B, 31/15 - (if ¬ 31/15 ≤ m i then 1/15 else 0 : ℝ) ≤
        X.bound i (univ.erase i) := fun i hi => by
      rw [X.bound_partner i hi]
      by_cases h : 31/15 ≤ m i
      · rw [ite_eq_right (not_not.mpr h), sub_zero]
        exact h
      · have := (dich i (mem_filter.mpr ⟨hi, h⟩)).1
        simp only [h, not_false_eq_true, ite_true]
        change _ ≤ m i
        linarith
    refine le_trans (le_of_eq ?_) (sum_le_sum e)
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
    ring
  have hSB : (#S : ℝ) ≤ #B := by exact_mod_cast card_le_card hS
  have h0 : (0:ℝ) ≤ #H := by positivity
  have h1 : (0:ℝ) ≤ #S := by positivity
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank
end
