module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Branch

/-! Every marked edge occurs once. Sum over the actual containment
forest before taking any coefficient bound or time comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut Network Diagram Diagram.Forest WordJet
open Cut.Scheme (merge)
open scoped Classical

variable {α β κ : Type} [Fintype κ] {s : Shape} {S : Scheme s α β κ}
    {a b : ℝ} {x : Data s} {E : Branch s → Program α β}
    (u v : Slot α β → Direction) (h : Routed S a b x E)
    (hx : Valid a b x) (ha : 1 < a) (hb : a^2 < b)
    (hw : ∀ i l, Plain (S.wall i l))

include h hx ha hb hw

theorem Routed.subtree_sum (i : Branch s) :
    closed u v (S.branch a b x i) (E i) =
      ∑ j ∈ subtree a b x univ i, piece S a b x E u v j := by
  suffices h' : ∀ n, ∀ i : Branch s, (subtree a b x univ i).card ≤ n →
      closed u v (S.branch a b x i) (E i) =
        ∑ j ∈ subtree a b x univ i, piece S a b x E u v j from h' _ i le_rfl
  intro n
  induction n with
  | zero =>
    intro i hi
    have he : i ∈ subtree a b x univ i := mem_subtree.mpr ⟨mem_univ _,Or.inl rfl⟩
    exact ((card_pos.mpr ⟨i,he⟩).not_ge hi).elim
  | succ n ih =>
    intro i hi
    rw [h.closed_branch u v ha hb hw,← sum_subtree hx ha hb (mem_univ i)]
    exact congrArg (_ + ·) (sum_congr rfl fun j hj =>
      ih j (Nat.le_of_lt_succ ((child_subtree_card_lt ha hb hj).trans_le hi)))

theorem Routed.total :
    variation (S.program a b x) u v =
      root u v (S.program a b x) + ∑ i : Chain s, ∑ l ∈ range (s.2.2 i+1),
        edge u v (S.wall i l) (upper S E i l) (lower S a b x i l) := by
  rw [closed_start]
  refine congrArg (_ + ·) ?_
  have hr : closed u v (S.program a b x) (Program.word 0) =
      ∑ i ∈ roots a b x univ, closed u v (S.branch a b x i) (E i) :=
    h.closed_group u v none
  rw [hr]
  simp_rw [h.subtree_sum u v hx ha hb hw]
  rw [sum_roots_subtree hx ha hb,Fintype.sum_sum_type]
  simp only [piece,sum_const_zero,zero_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
