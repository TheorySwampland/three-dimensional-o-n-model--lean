module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Scheme

/-! Each branch contributes one endpoint and each mark introduces a
bounded number of legs and completed factors. The resulting length and
the logarithm of the total variation are both linear in graph size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut

open Finset Network.Diagram
open Network.Diagram.Forest (children subtree roots)
open scoped Classical

variable {s : Shape} {α β κ : Type} [Fintype κ] {A B : ℝ} {x : Data s} {L : ℕ} {H : ℝ}

namespace Scheme

variable {S : Scheme s α β κ}

def count (L : ℕ) (i : Branch s) := 1 + Forest.length i * Wall.size L

def Bounded (S : Scheme s α β κ) (L : ℕ) (H : ℝ) : Prop :=
  ∀ i, ∀ j < s.2.2 i + 1, (S.wall i j).Bounded L H

theorem merge_budget {D : Finset (Branch s)} {P : Branch s → Program α β}
    {n m : Branch s → ℕ} {C : ℝ}
    (h : ∀ i ∈ D, (P i).Budget (n i) (C ^ m i)) :
    (merge D P).Budget (∑ i ∈ D, n i) (C ^ (∑ i ∈ D, m i)) := by
  have hh := Program.Budget.join (U := fun i : D => P i.val)
    (d := fun i => n i.val) (V := fun i => C ^ m i.val) fun i => h i.val i.property
  rw [prod_pow_eq_pow_sum] at hh
  rw [← D.sum_attach n,← D.sum_attach m]
  exact hh

theorem Bounded.branch (h : S.Bounded L H) (hx : Valid A B x) (hA : 1 < A) (hB : A^2 < B)
    (i : Branch s) :
    (S.branch A B x i).Budget (∑ j ∈ subtree A B x univ i, count L j)
      (Wall.fee κ H ^ (∑ j ∈ subtree A B x univ i, Forest.length j)) := by
  suffices hv : ∀ n, ∀ i : Branch s, (subtree A B x univ i).card ≤ n →
      (S.branch A B x i).Budget (∑ j ∈ subtree A B x univ i, count L j)
        (Wall.fee κ H ^ (∑ j ∈ subtree A B x univ i, Forest.length j)) from hv _ i le_rfl
  intro n
  induction n with
  | zero =>
    intro j hj
    have hj' : j ∈ subtree A B x univ j :=
      Forest.mem_subtree.mpr ⟨mem_univ _,Or.inl rfl⟩
    exact (not_lt_of_ge hj (card_pos.mpr ⟨j,hj'⟩)).elim
  | succ n ih =>
    intro j hj
    rw [S.branch_eq hA hB x,← Forest.sum_subtree hx hA hB (mem_univ j) (count L),
      ← Forest.sum_subtree hx hA hB (mem_univ j) Forest.length]
    cases j with
    | inl j =>
      rw [Forest.no_child_leg hA hB j,step]
      simpa only [sum_empty,count,Forest.length,zero_mul,add_zero,pow_zero,Multiset.card_singleton]
        using Program.Budget.word (β := β) {S.leg j}
    | inr j =>
      let D := children A B x univ (some (.inr j))
      have hm := merge_budget (D := D) (P := S.branch A B x)
        (n := fun i => ∑ u ∈ subtree A B x univ i, count L u)
        (m := fun i => ∑ u ∈ subtree A B x univ i, Forest.length u) (C := Wall.fee κ H)
        fun i hi => ih i (Nat.le_of_lt_succ ((Forest.child_subtree_card_lt hA hB hi).trans_le hj))
      rw [step]
      refine (Wall.packet_budget (s.2.2 j + 1) hm (h j)).mono ?_ ?_
      · unfold D count
        rw [Forest.length]
        omega
      · apply le_of_eq
        rw [Forest.length,← pow_add,add_comm _ (s.2.2 j + 1)]

theorem Bounded.program (h : S.Bounded L H) (hx : Valid A B x) (hA : 1 < A) (hB : A^2 < B) :
    (S.program A B x).Budget (endpoints s + marks s * Wall.size L) (Wall.fee κ H ^ marks s) := by
  have hb := merge_budget (D := roots A B x univ) (P := S.branch A B x)
    (n := fun i => ∑ u ∈ subtree A B x univ i, count L u)
    (m := fun i => ∑ u ∈ subtree A B x univ i, Forest.length u) (C := Wall.fee κ H)
    fun i _ => h.branch hx hA hB i
  rw [Forest.sum_roots_subtree hx hA hB,Forest.sum_roots_subtree hx hA hB] at hb
  simp only [count,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,← sum_mul,
    Forest.sum_length,Forest.card_branch] at hb
  exact hb

end Scheme

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut
end
