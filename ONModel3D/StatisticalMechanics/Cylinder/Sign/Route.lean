module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Definition
import Mathlib.Tactic

/-! Simple routes specified by their step origins, permitting deletion of loops. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

variable [DecidableEq I] {E : I → I → Prop} {i j k l : I} {U V : Finset I}

/-- The set indexes origins of steps. A vertex occurs at most once as an origin. -/
inductive Route (E : I → I → Prop) : I → I → Finset I → Prop
  | here (i : I) : Route E i i ∅
  | cons {i k j : I} {U : Finset I} (e : E i k) (hi : i ∉ U)
      (p : Route E k j U) : Route E i j (insert i U)

namespace Route

theorem suffix (p : Route E i j U) (hk : k ∈ U) :
    ∃ V ⊆ U, Route E k j V := by
  induction p with
  | here => simp at hk
  | @cons i l j U e hi p ih =>
    rcases Finset.mem_insert.mp hk with h | h
    · subst k
      exact ⟨_, Finset.Subset.refl _, cons e hi p⟩
    obtain ⟨V, hV, q⟩ := ih h
    exact ⟨V, hV.trans (Finset.subset_insert _ _), q⟩

theorem prepend (p : Route E i j U) (e : E k i) :
    ∃ V ⊆ insert k U, Route E k j V := by
  by_cases hk : k ∈ U
  · obtain ⟨V, hV, q⟩ := p.suffix hk
    exact ⟨V, hV.trans (Finset.subset_insert _ _), q⟩
  exact ⟨_, Finset.Subset.refl _, cons e hk p⟩

theorem join (p : Route E i j U) (q : Route E j k V) :
    ∃ W ⊆ U ∪ V, Route E i k W := by
  induction p with
  | here => exact ⟨V, Finset.subset_union_right, q⟩
  | @cons i l j U e hi p ih =>
    obtain ⟨S, hS, r⟩ := ih q
    obtain ⟨W, hW, t⟩ := r.prepend e
    exact ⟨W, hW.trans (by rw [Finset.insert_union]; exact Finset.insert_subset_insert _ hS), t⟩

theorem map [DecidableEq T] {E' : T → T → Prop} (p : Route E i j U)
    (f : I → T) (hf : ∀ i k, E i k → E' (f i) (f k)) :
    ∃ W ⊆ U.image f, Route E' (f i) (f j) W := by
  induction p with
  | here => exact ⟨∅, Finset.empty_subset _, here _⟩
  | @cons i l j U e hi p ih =>
    obtain ⟨S, hS, q⟩ := ih
    obtain ⟨W, hW, t⟩ := q.prepend (hf _ _ e)
    exact ⟨W, hW.trans (by rw [Finset.image_insert]; exact Finset.insert_subset_insert _ hS), t⟩

theorem change (p : Route E i j U) {S : Finset I} (hU : U ⊆ S) (w : I → ℝ) {d : ℝ}
    (he : ∀ a ∈ S, ∀ b, E a b → (∃ R ⊆ S, Route E a j R) → (∃ R ⊆ S, Route E b j R) →
      |w a - w b| ≤ d) :
    |w i - w j| ≤ U.card * d := by
  induction p with
  | here => simp
  | @cons i k j U e hi p ih =>
    have hu := (Finset.subset_insert i U).trans hU
    have h₀ := he i (hU (Finset.mem_insert_self _ _)) k e ⟨_, hU, cons e hi p⟩ ⟨_, hu, p⟩
    have h₁ := ih hu he
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    linarith only [h₀, h₁, abs_sub_le (w i) (w k) (w j)]

end Route

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
