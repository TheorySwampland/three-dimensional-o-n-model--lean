module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Packet

/-! The subtree partition counts a marked input leg exactly once, either in the open word or in a single finished word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source

open Finset
open Speed.Depth.Radial.Magnetic.Word.Cut (Program Wall)
open Speed.Depth.Radial.Magnetic.Word
open scoped Classical

variable {α β κ : Type} [Fintype κ] {t : α} {P : Program α β} {n : ℕ}
    {s : Diagram.Shape}

open Diagram (Branch Valid)
open Diagram.Forest (children subtree roots)

variable {A B a b u v : ℝ} {x : Diagram.Data s} (Δ : ℝ)
    (c : κ → Eliminate.Label a b →₀ ℝ) (d : κ → Eliminate.Label u v →₀ ℝ)

def weight (q : Diagram.Leg s) (j : Branch s) : ℕ := if Sum.inl q = j then 1 else 0

theorem branch_degree (hx : Valid A B x) (hA : 1 < A) (hB : A^2 < B)
    (q : Diagram.Leg s) (i : Branch s) :
    Degree (.inl q) ((Cut.scheme Δ c d s).branch A B x i)
      (∑ j ∈ subtree A B x univ i, weight q j) := by
  let S := Cut.scheme Δ c d s
  suffices hv : ∀ n, ∀ i : Branch s, (subtree A B x univ i).card ≤ n →
      Degree (.inl q) (S.branch A B x i)
        (∑ j ∈ subtree A B x univ i, weight q j) from hv _ i le_rfl
  intro n
  induction n with
  | zero =>
    intro i hi
    have hs : i ∈ subtree A B x univ i := Diagram.Forest.mem_subtree.mpr ⟨mem_univ _,Or.inl rfl⟩
    exact ((card_pos.mpr ⟨i,hs⟩).not_ge hi).elim
  | succ n ih =>
    intro i hi
    rw [S.branch_eq hA hB x,← Diagram.Forest.sum_subtree hx hA hB (mem_univ i) (weight q)]
    cases i with
    | inl i =>
      rw [Diagram.Forest.no_child_leg hA hB i,Cut.Scheme.step,sum_empty,add_zero]
      simpa only [weight,Multiset.count_singleton,Sum.inl.injEq] using!
        Degree.word (β := Cut.Key s κ) (Sum.inl q : Cut.Atom s) {Sum.inl i}
    | inr i =>
      have hm := Degree.merge (D := children A B x univ (some (.inr i))) (U := S.branch A B x)
        (d := fun k => ∑ j ∈ subtree A B x univ k, weight q j)
        fun k hk => ih k (Nat.le_of_lt_succ ((Diagram.Forest.child_subtree_card_lt hA hB hk).trans_le hi))
      rw [Cut.Scheme.step,show weight q (.inr i) = 0 from ite_eq_right (fun e => nomatch e),zero_add]
      exact unchanged Δ c d hm i _

theorem once (hx : Valid A B x) (hA : 1 < A) (hB : A^2 < B) (q : Diagram.Leg s) :
    Degree (.inl q) ((Cut.scheme Δ c d s).program A B x) 1 := by
  have h := Degree.merge (D := roots A B x univ) (U := (Cut.scheme Δ c d s).branch A B x)
    (d := fun k => ∑ j ∈ subtree A B x univ k, weight q j)
    fun k _ => branch_degree Δ c d hx hA hB q k
  rw [Diagram.Forest.sum_roots_subtree hx hA hB] at h
  simpa only [weight,sum_ite_eq,mem_univ,ite_true] using! h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source
end
