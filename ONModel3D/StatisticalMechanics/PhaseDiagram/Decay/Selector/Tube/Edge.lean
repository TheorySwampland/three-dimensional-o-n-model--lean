module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Join

/-! The inverse lengths of the edges inside a component when two components are joined,
non-gaussianity/plateau/prism.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {d : V → V → ℝ} {nx : V → Option V} {A B C : Finset V} {l : ℝ}

/-- The inverse length of the edge from `i` if it ends in `A`. -/
def edge (d : V → V → ℝ) (nx : V → Option V) (A : Finset V) (i : V) : ℝ :=
  match nx i with
  | some j => if j ∈ A then (d i j)⁻¹ else 1
  | none => 1

/-- One if the edge from `i` ends in `A`. -/
def inner (nx : V → Option V) (A : Finset V) (i : V) : ℕ :=
  match nx i with
  | some j => if j ∈ A then 1 else 0
  | none => 0

/-- The product of the inverse lengths of the edges inside `A`. -/
def weight (d : V → V → ℝ) (nx : V → Option V) (A : Finset V) : ℝ := ∏ i ∈ A, edge d nx A i

/-- The number of edges inside `A`. -/
def degree (nx : V → Option V) (A : Finset V) : ℕ := ∑ i ∈ A, inner nx A i

omit [Fintype V] in
theorem edge_pos (hd : ∀ i j, nx i = some j → 0 < d i j) (A : Finset V) (i : V) :
    0 < edge d nx A i := by
  rw [edge]
  rcases h : nx i with _ | j
  · exact one_pos
  · dsimp only
    split_ifs
    exacts [inv_pos.mpr (hd i j h), one_pos]

omit [Fintype V] in
theorem weight_pos (hd : ∀ i j, nx i = some j → 0 < d i j) (A : Finset V) : 0 < weight d nx A :=
  prod_pos fun i _ => edge_pos hd A i

omit [Fintype V] in
/-- The edges from one part of a union. -/
theorem side_le (hl : 0 < l) (hd : ∀ i j, nx i = some j → 0 < d i j)
    (hlen : ∀ i ∈ A, ∀ j ∈ B, l ≤ d i j) :
    ∃ x : ℕ, ∑ i ∈ A, inner nx (A ∪ B) i = degree nx A + x ∧
      ∏ i ∈ A, edge d nx (A ∪ B) i ≤ weight d nx A * l⁻¹ ^ x ∧
      (x ≠ 0 → ∃ i ∈ A, ∃ j ∈ B, nx i = some j) := by
  refine ⟨∑ i ∈ A, (inner nx (A ∪ B) i - inner nx A i), ?_, ?_, fun hx => ?_⟩
  · rw [degree, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : inner nx A i ≤ inner nx (A ∪ B) i := by
      rw [inner, inner]
      rcases nx i with _ | j
      · rfl
      · dsimp only
        by_cases hj : j ∈ A <;> simp [hj]
    omega
  · rw [weight, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => (edge_pos hd _ i).le) fun i hi => ?_
    rw [edge, edge, inner, inner]
    rcases h' : nx i with _ | j
    · simp
    · dsimp only
      by_cases hj : j ∈ A
      · simp [hj]
      · by_cases hj' : j ∈ B
        · simp only [mem_union, hj, hj', or_true, ite_true, ite_false, one_mul, Nat.sub_zero, pow_one]
          exact inv_anti₀ hl (hlen i hi j hj')
        · simp [hj, hj']
  · obtain ⟨i, hi, h0⟩ := exists_ne_zero_of_sum_ne_zero hx
    rw [inner, inner] at h0
    rcases h' : nx i with _ | j
    · simp [h'] at h0
    · refine ⟨i, hi, j, ?_, h'⟩
      by_contra hj
      simp [h', hj] at h0

omit [Fintype V] in
/-- The edges inside a union of two parts at distance at least `l`. -/
theorem union_le (hl : 0 < l) (hd : ∀ i j, nx i = some j → 0 < d i j)
    (hlen : ∀ i ∈ A, ∀ j ∈ B, l ≤ d i j ∧ l ≤ d j i) (h : Disjoint A B) :
    ∃ x : ℕ, degree nx (A ∪ B) = degree nx A + degree nx B + x ∧
      weight d nx (A ∪ B) ≤ weight d nx A * weight d nx B * l⁻¹ ^ x ∧
      (x ≠ 0 → ∃ i j, nx i = some j ∧ (i ∈ A ∧ j ∈ B ∨ i ∈ B ∧ j ∈ A)) := by
  obtain ⟨x, h1, h2, h3⟩ := side_le hl hd (fun i hi j hj => (hlen i hi j hj).1)
  obtain ⟨y, h4, h5, h6⟩ := side_le (A := B) (B := A) hl hd
    (fun i hi j hj => (hlen j hj i hi).2)
  rw [union_comm] at h4 h5
  refine ⟨x + y, ?_, ?_, fun hxy => ?_⟩
  · rw [degree, sum_union h, h1, h4]; ring
  · rw [weight, prod_union h, pow_add]
    refine (mul_le_mul h2 h5 (prod_nonneg fun i _ => (edge_pos hd _ i).le) (mul_nonneg
      (weight_pos hd A).le (by positivity))).trans_eq (by ring)
  · by_cases hx : x = 0
    · obtain ⟨i, hi, j, hj, h'⟩ := h6 (by omega)
      exact ⟨i, j, h', .inr ⟨hi, hj⟩⟩
    · obtain ⟨i, hi, j, hj, h'⟩ := h3 hx
      exact ⟨i, j, h', .inl ⟨hi, hj⟩⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube
end
