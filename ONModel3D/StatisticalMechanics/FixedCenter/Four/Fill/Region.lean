module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill.Definition
import Mathlib.Tactic

/-! Counting the affected edges, including unchanged centers whose
means can change when their neighboring spins are replaced. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill

open MeasureTheory Finset
open Four.Stream
open LeeYang (prior)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {I : Finset E} {β K R Δ : ℝ} {m : ℕ}

omit [DecidableEq V] [DecidableEq E] in
@[simp] theorem mem_centers (j : Center E) : j ∈ centers I ↔ j.1 ∈ I := by simp [centers]

omit [DecidableEq V] [DecidableEq E] in
@[simp] theorem mem_indices (j : Index E) : j ∈ indices I ↔ j.1.1.1 ∈ I := by simp [indices]

omit [DecidableEq V] [DecidableEq E] in
@[simp] theorem card_centers (I : Finset E) : (centers I).card = 2 * I.card := by
  simp [centers, Nat.mul_comm]

omit [DecidableEq V] [DecidableEq E] in
@[simp] theorem card_indices (I : Finset E) : (indices I).card = 8 * I.card := by
  simp [indices]
  ring

omit [DecidableEq E] in
theorem u_mem (G : Graph N V E) {e : E} (he : e ∈ I) : G.u e ∈ X G I :=
  mem_union_left _ (mem_image_of_mem G.u he)

omit [DecidableEq E] in
theorem v_mem (G : Graph N V E) {e : E} (he : e ∈ I) : G.v e ∈ X G I :=
  mem_union_right _ (mem_image_of_mem G.v he)

omit [DecidableEq E] in
theorem card_X (G : Graph N V E) (I : Finset E) : (X G I).card ≤ 2 * I.card := by
  rw [X, two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

variable [Fintype E]

def touched (G : Graph N V E) (I : Finset E) : Finset E :=
  (X G I).biUnion (fun v => univ.filter fun e => G.u e = v ∨ G.v e = v)

theorem mem_touched (G : Graph N V E) (I : Finset E) (e : E) :
    e ∈ touched G I ↔ G.u e ∈ X G I ∨ G.v e ∈ X G I := by
  simp only [touched, mem_biUnion, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨v,hv,h | h⟩
    · exact Or.inl (h.symm ▸ hv)
    exact Or.inr (h.symm ▸ hv)
  rintro (hu | hv)
  exacts [⟨_,hu,Or.inl rfl⟩, ⟨_,hv,Or.inr rfl⟩]

theorem subset_touched (G : Graph N V E) (I : Finset E) : I ⊆ touched G I :=
  fun e he => (mem_touched G I e).mpr (.inl (u_mem G he))

theorem card_touched (hd : Degree G) (I : Finset E) : (touched G I).card ≤ 12 * I.card := by
  refine card_biUnion_le.trans ((sum_le_sum fun v _ => hd v).trans ?_)
  rw [sum_const, smul_eq_mul]
  have := card_X G I
  omega

omit [Fintype E] in
theorem replace_marked (G : Graph N V E) (x y : Base N V E) {j : Center E} (hj : j.1 ∈ I) :
    G.μ (replace G I x y).1 j = G.μ y.1 j ∧ (replace G I x y).2 j = y.2 j := by
  simp only [Graph.μ, Graph.A, replace, piecewise_eq_of_mem _ _ _ (u_mem G hj),
    piecewise_eq_of_mem _ _ _ (v_mem G hj), piecewise_eq_of_mem _ _ _ ((mem_centers _).mpr hj),
    and_self]

theorem replace_untouched (G : Graph N V E) (x y : Base N V E) {j : Center E}
    (hj : j.1 ∉ touched G I) :
    G.μ (replace G I x y).1 j = G.μ x.1 j ∧ (replace G I x y).2 j = x.2 j := by
  obtain ⟨hu,hv⟩ := not_or.mp (mt (mem_touched G I _).mpr hj)
  have h : j ∉ centers I := fun h => hj (subset_touched G I ((mem_centers _).mp h))
  simp only [Graph.μ, Graph.A, replace, piecewise_eq_of_notMem _ _ _ hu,
    piecewise_eq_of_notMem _ _ _ hv, piecewise_eq_of_notMem _ _ _ h, and_self]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill
end
