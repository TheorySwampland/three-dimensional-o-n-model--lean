module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot.Definition

/-! The incident edge set of one position has size at most six. The two branches are counted separately even at a loop. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot

open Finset MeasureTheory PhaseDiagram LeeYang
open Four.Stream
open Leaf (Side corner)
open scoped ENNReal ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ C R b s h δ y θ : ℝ}
variable (G : Graph N V E)

variable [DecidableEq V] [DecidableEq E] [Fintype E]
variable {j : Site V E} {i : Side E} {I : Finset E}

instance (j : Site V E) (I : Finset E) : Decidable (patch G I j) := by
  cases j <;> simp only [patch,Sum.elim_inl,Sum.elim_inr] <;> infer_instance

theorem mem_ends : i ∈ ends G j ↔ atSide G true i = j ∨ atSide G false i = j := by
  simp [ends]

theorem incident (i : Side E) (p : Bool) : i ∈ ends G (atSide G p i) := by
  cases p <;> simp [mem_ends]

theorem mem_edge {e : E} :
    e ∈ localEdge G j ↔ Sum.inl (G.u e) = j ∨ Sum.inl (G.v e) = j ∨ Sum.inr e = j := by
  simp [localEdge]

theorem edge_of_mem (hi : i ∈ ends G j) : i.1 ∈ localEdge G j := by
  rw [mem_ends] at hi
  rw [mem_edge]
  rcases i with ⟨e,_|_⟩ <;> simp only [atSide,corner,Bool.false_eq_true,ite_true,ite_false] at hi ⊢ <;>
    tauto

theorem edge_card {G : Graph N V E} (hd : Fill.Degree G) (j : Site V E) :
    (localEdge G j).card ≤ 6 := by
  cases j with
  | inl v => simpa [localEdge] using hd v
  | inr e =>
    have he : localEdge G (.inr e) = {e} := by ext x; simp [mem_edge]
    rw [he,card_singleton]
    norm_num

theorem ends_card {G : Graph N V E} (hd : Fill.Degree G) (j : Site V E) :
    (ends G j).card ≤ 12 := by
  have h : ends G j ⊆ localEdge G j ×ˢ univ :=
    fun i hi => mem_product.mpr ⟨edge_of_mem G hi, mem_univ _⟩
  refine (card_le_card h).trans ?_
  rw [card_product, card_univ, Fintype.card_bool]
  exact Nat.mul_le_mul_right 2 (edge_card hd j)

theorem off {e : E} (he : e ∈ localEdge G j) (hn : ¬patch G I j) : e ∉ I := by
  intro hi
  apply hn
  rcases (mem_edge G).mp he with rfl|rfl|rfl
  · exact Fill.u_mem G hi
  · exact Fill.v_mem G hi
  · exact hi

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot
end
