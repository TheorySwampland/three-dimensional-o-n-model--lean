module

public import ONModel3D.StatisticalMechanics.Cylinder.High.Load
import Mathlib.Tactic

/-! The chain rule as a double telescoping sum over two finite sets of observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N L b d : ℕ+} {β ρ m δ h ε : ℝ}

variable {V : Type} [DecidableEq V] {A B : Finset V}

theorem collect (F : Finset V → ℝ) (K : ℝ)
    (h : ∀ x ∈ A, ∀ S ⊆ A, x ∉ S → F (insert x S) - F S ≤ K) :
    F A - F ∅ ≤ (A.card:ℝ) * K := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have hs := Finset.subset_insert x S
    have hi := ih fun y hy T ht => h y (hs hy) T (ht.trans hs)
    have hn := h x (Finset.mem_insert_self x S) S hs hx
    rw [Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
    linarith only [hi, hn]

theorem chain (F : Finset V → ℝ) (K : ℝ) (hd : Disjoint A B)
    (h : ∀ x ∈ A, ∀ y ∈ B, ∀ S : Finset V, x ∉ S → y ∉ S →
      F (S ∪ {x} ∪ {y}) + F S - (F (S ∪ {x}) + F (S ∪ {y})) ≤ K) :
    F (A ∪ B) + F ∅ - (F A + F B) ≤ A.card * (B.card * K) := by
  let g (S : Finset V) := F (S ∪ B) - F S
  have hi : g A - g ∅ ≤ A.card * (B.card * K) := by
    refine collect g _ fun x hx S hs hx' => ?_
    let f (T : Finset V) := F (insert x (S ∪ T)) - F (S ∪ T)
    have hj : f B - f ∅ ≤ B.card * K := by
      refine collect f _ fun y hy T ht hy' => ?_
      have h₁ : x ∉ S ∪ T := fun hm => (Finset.mem_union.mp hm).elim hx'
        (fun hxT => Finset.disjoint_left.mp hd hx (ht hxT))
      have h₂ : y ∉ S ∪ T := fun hm => (Finset.mem_union.mp hm).elim
        (fun hyS => Finset.disjoint_left.mp hd (hs hyS) hy) hy'
      have he := h x hx y hy (S ∪ T) h₁ h₂
      simp only [f, Finset.union_insert, Finset.union_singleton, Finset.insert_comm y x] at he ⊢
      linarith only [he]
    simp only [g, f, Finset.union_empty, Finset.insert_union] at hj ⊢
    linarith only [hj]
  simp only [g, Finset.empty_union] at hi
  linarith only [hi]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end
