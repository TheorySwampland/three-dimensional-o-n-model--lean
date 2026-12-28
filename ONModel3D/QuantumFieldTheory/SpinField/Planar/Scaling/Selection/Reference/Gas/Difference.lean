module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Tactic.Ring

/-! Finite inclusion-exclusion for a function of a set of polymers.
The contribution of a subset vanishes if the function separates
over two nonempty parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas

open Finset
open scoped Classical

variable {I A : Type*} [CommRing A]

def difference (f : Finset I → A) (s : Finset I) :=
  ∑ t ∈ s.powerset, (-1)^(s.card - t.card) * f t

namespace difference

variable (f : Finset I → A) {s t : Finset I} {i : I}

theorem step (hi : i ∉ s) :
    difference f (insert i s) = difference (fun t => f (insert i t) - f t) s := by
  rw [difference, sum_powerset_insert hi, ← sum_add_distrib, difference]
  refine sum_congr rfl fun t ht => ?_
  have hu := mem_powerset.mp ht
  have hc := card_le_card hu
  rw [card_insert_of_notMem hi,card_insert_of_notMem (notMem_mono hu hi),
    show s.card + 1 - t.card = s.card - t.card + 1 by omega,
    Nat.add_sub_add_right,pow_succ]
  ring

theorem total (s : Finset I) : ∑ t ∈ s.powerset, difference f t = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [difference]
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi, ih]
    have he : (∑ t ∈ s.powerset, difference f (insert i t)) =
        ∑ t ∈ s.powerset, difference (fun u => f (insert i u) - f u) t :=
      sum_congr rfl fun _ ht => step f (notMem_mono (mem_powerset.mp ht) hi)
    rw [he, ih, add_sub_cancel]

theorem irrelevant (hi : i ∈ s) (he : ∀ t ⊆ s, f (insert i t) = f t) :
    difference f s = 0 := by
  rw [← insert_erase hi, step f (notMem_erase i s)]
  refine sum_eq_zero fun t ht => ?_
  dsimp only
  rw [he t ((mem_powerset.mp ht).trans (erase_subset _ _)), sub_self,mul_zero]

theorem separate (hs : s.Nonempty) (ht : t.Nonempty) (hd : Disjoint s t)
    (he : ∀ u ⊆ s ∪ t, f u = f (u ∩ s) + f (u ∩ t)) :
    difference f (s ∪ t) = 0 := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := ht
  have ha : difference (fun u => f (u ∩ s)) (s ∪ t) = 0 :=
    irrelevant _ (mem_union_right s hj) (fun _ _ =>
      congrArg f (insert_inter_of_notMem (disjoint_left.mp hd.symm hj)))
  have hb : difference (fun u => f (u ∩ t)) (s ∪ t) = 0 :=
    irrelevant _ (mem_union_left t hi) (fun _ _ =>
      congrArg f (insert_inter_of_notMem (disjoint_left.mp hd hi)))
  have hf : difference f (s ∪ t) =
      difference (fun u => f (u ∩ s)) (s ∪ t) +
      difference (fun u => f (u ∩ t)) (s ∪ t) := by
    unfold difference
    rw [← sum_add_distrib]
    exact sum_congr rfl fun u hu => by rw [he u (mem_powerset.mp hu), mul_add]
  rw [hf, ha, hb, add_zero]

end difference

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas
