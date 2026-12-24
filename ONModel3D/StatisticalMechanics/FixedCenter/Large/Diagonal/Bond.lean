module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Growth
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift.Definition

/-! The couplings of a graph with a field as a matrix on the sites and one more
site, with the local bounds at an independent set,
uniform-phase-diagram/arm/diagonal.md, lines 24–32. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

open Lift

variable {I E : Type} [Fintype E] [DecidableEq I] (u v : E → I) (A : E → ℝ) (g : I → ℝ)

/-- The strength of all edges between two sites. -/
def strength (i j : I) : ℝ :=
  if i = j then 0 else ∑ e, A e * ((if u e = i ∧ v e = j then 1 else 0) +
    if u e = j ∧ v e = i then 1 else 0)

/-- The matrix of couplings, with the field as the coupling to one more site. -/
def bond : Option I → Option I → ℝ
  | some i, some j => strength u v A i j
  | some i, none => g i
  | none, some i => g i
  | none, none => 0

variable {u v A g}

theorem strength_nonneg (hA : ∀ e, 0 ≤ A e) (i j : I) : 0 ≤ strength u v A i j := by
  rw [strength]
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun e _ => mul_nonneg (hA e) (by split_ifs <;> norm_num)

theorem strength_symm (i j : I) : strength u v A i j = strength u v A j i := by
  rw [strength, strength]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    exact Finset.sum_congr rfl fun e _ => by rw [add_comm]

theorem coupling_bond (hA : ∀ e, 0 ≤ A e) (hg : ∀ i, 0 ≤ g i) : Coupling (bond u v A g) where
  symm x y := by
    cases x <;> cases y
    · rfl
    · rfl
    · rfl
    · exact strength_symm _ _
  loop x := by
    cases x
    · rfl
    · simp [bond, strength]
  nonneg x y := by
    cases x <;> cases y
    · exact le_rfl
    · exact hg _
    · exact hg _
    · exact strength_nonneg hA _ _

/-- A nonzero strength comes from an edge. -/
theorem exists_edge {i j : I} (h : strength u v A i j ≠ 0) : i ≠ j ∧ ∃ e, A e ≠ 0 ∧
    ((u e = i ∧ v e = j) ∨ (u e = j ∧ v e = i)) := by
  rw [strength] at h
  split_ifs at h with hij
  · exact (h rfl).elim
  refine ⟨hij, ?_⟩
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨e, left_ne_zero_of_mul he, ?_⟩
  by_contra hn
  rw [not_or] at hn
  simp [hn.1, hn.2] at he

theorem le_strength (hA : ∀ e, 0 ≤ A e) {i j : I} (hij : i ≠ j) {e : E}
    (he : (u e = i ∧ v e = j) ∨ (u e = j ∧ v e = i)) : A e ≤ strength u v A i j := by
  rw [strength, ite_eq_right hij]
  refine le_trans ?_ (Finset.single_le_sum (f := fun e => A e *
    ((if u e = i ∧ v e = j then 1 else 0) + if u e = j ∧ v e = i then 1 else 0))
      (fun e _ => mul_nonneg (hA e) (by split_ifs <;> norm_num)) (Finset.mem_univ e))
  refine le_mul_of_one_le_right (hA e) ?_
  rcases he with h | h
  · rw [ite_eq_left h]
    split_ifs <;> norm_num
  · rw [ite_eq_left h]
    split_ifs <;> norm_num

/-- The sum of all strengths at a site. -/
theorem sum_strength_le [Fintype I] (hA : ∀ e, 0 ≤ A e) (i : I) :
    ∑ j, strength u v A i j ≤ 2 * ∑ e ∈ star u v A i, A e := by
  have h1 (j : I) : strength u v A i j ≤ ∑ e, A e * ((if u e = i ∧ v e = j then 1 else 0) +
      if u e = j ∧ v e = i then 1 else 0) := by
    rw [strength]
    split_ifs
    · exact Finset.sum_nonneg fun e _ => mul_nonneg (hA e) (by split_ifs <;> norm_num)
    · exact le_rfl
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  have h2 (e : E) : ∑ j, A e * ((if u e = i ∧ v e = j then 1 else 0) +
      if u e = j ∧ v e = i then 1 else 0) =
        A e * ((if u e = i then 1 else 0) + if v e = i then 1 else 0) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    congr 2
    · by_cases h : u e = i <;> simp [h]
    · by_cases h : v e = i <;> simp [h]
  simp only [h2]
  refine (Finset.sum_subset (Finset.subset_univ (star u v A i)) fun e _ he => ?_).symm.le.trans
    (Finset.sum_le_sum fun e _ => ?_)
  · rw [mem_star, not_and_or, not_not, not_or] at he
    rcases he with h | h
    · rw [h, zero_mul]
    · simp [h.1, h.2]
  · rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hA e)

variable [Fintype I] {S : Finset I} {d : ℕ} {k K : ℝ}

theorem mem_near_some {i j : I} : some j ∈ near (bond u v A g) none (some i) ↔
    strength u v A i j ≠ 0 := by
  rw [near, Finset.mem_filter]
  exact ⟨fun h => h.2.2, fun h => ⟨Finset.mem_univ _, by simp, h⟩⟩

theorem near_of_mem {i j : I} (h : some j ∈ near (bond u v A g) none (some i)) :
    Near u v A i j := by
  obtain ⟨-, e, he, h1⟩ := exists_edge (mem_near_some.mp h)
  exact Or.inr ⟨e, he, h1⟩

theorem card_near_le (i : I) : (near (bond u v A g) none (some i)).card ≤ (star u v A i).card := by
  let f (e : E) : Option I := some (if u e = i then v e else u e)
  have h1 : near (bond u v A g) none (some i) ⊆ (star u v A i).image f := by
    intro x hx
    cases x with
    | none => exact absurd rfl (Finset.mem_filter.mp hx).2.1
    | some j =>
      obtain ⟨hij, e, he, h1⟩ := exists_edge (mem_near_some.mp hx)
      refine Finset.mem_image.mpr ⟨e, mem_star.mpr ⟨he, ?_⟩, ?_⟩
      · exact h1.imp (fun h => h.1) (fun h => h.2)
      · rcases h1 with h | h
        · simp [f, h.1, h.2]
        · have : u e ≠ i := fun h' => hij (h'.symm.trans h.1)
          simp [f, h.1, hij.symm]
  exact (Finset.card_le_card h1).trans Finset.card_image_le

/-- The local bounds for the matrix. -/
theorem sparse_bond (hl : Local u v A g S d k K) (hK : 0 ≤ K) :
    Sparse (bond u v A g) none (S.image some) d (K + 2 * (d * K)) where
  degree x hx := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact (card_near_le i).trans (hl.degree i hi i (Near.refl i))
  upper x hx y := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hd : 0 ≤ d * K := by positivity
    cases y with
    | none => exact (hl.field i hi i (Near.refl i)).trans (by linarith only [hd])
    | some j =>
      have h1 := Finset.single_le_sum (f := strength u v A i)
        (fun j _ => strength_nonneg hl.coupling_nonneg i j) (Finset.mem_univ j)
      have h2 := sum_strength_le (u := u) (v := v) hl.coupling_nonneg i
      have h3 := hl.strength hK hi (Near.refl i)
      change strength u v A i j ≤ _
      linarith only [h1, h2, h3, hK]
  independent x hx y hy := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    by_contra h
    obtain ⟨-, e, he, h1⟩ := exists_edge (u := u) (v := v) (A := A) (i := i) (j := j) h
    refine hl.independent e he ?_
    rcases h1 with h | h
    · exact ⟨h.1 ▸ hi, h.2 ▸ hj⟩
    · exact ⟨h.1 ▸ hj, h.2 ▸ hi⟩

theorem bond_lower (hl : Local u v A g S d k K) : ∀ x ∈ S.image some,
    ∀ y ∈ near (bond u v A g) none x, k ≤ bond u v A g x y := by
  intro x hx y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  cases y with
  | none => exact absurd rfl (Finset.mem_filter.mp hy).2.1
  | some j =>
    obtain ⟨hij, e, he, h1⟩ := exists_edge (mem_near_some.mp hy)
    refine (hl.lower e he ?_).trans (le_strength hl.coupling_nonneg hij h1)
    rcases h1 with h | h
    · exact Or.inl (by rw [h.1]; exact hi)
    · exact Or.inr (by rw [h.2]; exact hi)

theorem bond_sum (hl : Local u v A g S d k K) (hK : 0 ≤ K) : ∀ x ∈ S.image some,
    ∀ z ∈ ball (bond u v A g) none x, ∑ w, bond u v A g z w ≤ K + 2 * (d * K) := by
  intro x hx z hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have h (j : I) (hj : Near u v A i j) : ∑ w, bond u v A g (some j) w ≤ K + 2 * (d * K) := by
    rw [Fintype.sum_option]
    refine add_le_add (hl.field i hi j hj) ((sum_strength_le hl.coupling_nonneg j).trans ?_)
    exact mul_le_mul_of_nonneg_left (hl.strength hK hi hj) (by norm_num)
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact h i (Near.refl i)
  · cases z with
    | none => exact absurd rfl (Finset.mem_filter.mp hz).2.1
    | some j => exact h j (near_of_mem hz)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end
