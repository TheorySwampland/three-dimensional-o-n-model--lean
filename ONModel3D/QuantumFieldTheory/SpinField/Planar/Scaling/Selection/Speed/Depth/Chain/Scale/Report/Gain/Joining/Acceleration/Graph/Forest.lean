module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Template

/-! Interpret a legal forest in the magnetic polynomial algebra.
The values at the branches satisfy the item recursion as soon
as the depth limit dominates the subtree cardinality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph

open Network Network.Flow
open Network.Flow.Mark
open Network.Flow.Slot (ValidLocal)
open Critical (Spacing)
open Critical.Interaction (Kernel)
open QFTInfra.Foundation (Point radius)
open Mobius.Table (Kit tree run kids_eq zoom stretch)
open Diagram.Forest (subtree children child_subtree_card_lt)
open Finset
open scoped Classical

variable {κ : Type} [Fintype κ] {K : Kernel 2} {Δ A B u : ℝ} {k : Kit κ}
    {F : Frame κ} {w : Flow.Family}

def rule (K : Kernel 2) (Δ : ℝ) (k : Kit κ) (B : ℝ) : Item → Mobius.Table → Mobius.Table
  | .inl x, _ => fieldAt Δ x
  | .inr x, X => Mobius.Table.run K Δ k B x.1 x.2.1.val (x.2.2+1) X

def table (K : Kernel 2) (Δ : ℝ) (k : Kit κ) (F : Frame κ) (w : Flow.Family) :=
  Tree.merge F.protect F.ratio.val (Tree.data w)
    (tree K Δ k F.ratio.val (Tree.data w) (Fintype.card (Diagram.Branch (form (kinds w))))) none

private theorem stable {s : Diagram.Shape} {x : Diagram.Data s} (hA : 1 < A)
    (hB : A^2 < B) (hx : Diagram.Valid A B x) (n : ℕ)
    (i : Diagram.Branch s) (hi : (subtree A B x univ i).card ≤ n) :
    tree K Δ k B x (n+1) i = tree K Δ k B x n i := by
  induction n generalizing i with
  | zero =>
    have hs : i ∈ subtree A B x univ i := Diagram.Forest.mem_subtree.mpr ⟨mem_univ _,Or.inl rfl⟩
    exact ((card_pos.mpr ⟨i,hs⟩).not_ge hi).elim
  | succ n ih =>
    cases i with
    | inl i => rfl
    | inr i =>
      rw [tree,tree,kids_eq hA hB hx]
      exact congrArg _ (prod_congr rfl fun j hj => ih j (Nat.le_of_lt_succ
        ((child_subtree_card_lt hA hB hj).trans_le hi)))

theorem evaluates (h : Fit F) (hw : Legal F.protect F.ratio.val w.2) :
    Tree.Evaluates F.protect F.ratio.val (rule K Δ k F.ratio.val) (Tree.nodes w)
      (table K Δ k F w) := by
  have hx : Diagram.Valid F.protect F.ratio.val (Tree.data w) :=
    valid_draw h.one F.ratio_ge h.ratio (P := kinds w) (fun _ => rfl) hw
  have hp := one_lt_two.trans_le (Mark.Book.bound h)
  refine Tree.build_draw h.one F.ratio_ge hw fun i => ?_
  conv_lhs => rw [← stable hp h.ratio hx _ i (card_le_univ _)]
  cases i with
  | inl i => rfl
  | inr i => rw [tree,kids_eq hp h.ratio hx]; rfl

theorem reference (h : Fit F) (hw : Legal F.protect F.ratio.val w.2) :
    Flow.reference K Δ k F.protect F.ratio.val w = Mobius.Table.value K (table K Δ k F w) := by
  have hx : Diagram.Valid F.protect F.ratio.val (Tree.data w) :=
    valid_draw h.one F.ratio_ge h.ratio (P := kinds w) (fun _ => rfl) hw
  rw [reference_eq hw]
  change Mobius.Table.diagram K Δ k F.ratio.val (Tree.data w) = _
  rw [Mobius.Table.diagram,kids_eq (one_lt_two.trans_le (Mark.Book.bound h)) h.ratio hx]
  rfl

theorem plain (h : Fit F) (hw : Legal F.protect F.ratio.val w.2) (hp : Plain w) :
    table K Δ k F w = allLegs (fieldAt Δ) w := by
  have he := Tree.flat (rule K Δ k F.ratio.val) (s := Tree.nodes w)
    (fun i _ => Tree.no_inside h.one F.ratio_ge hp i)
  refine ((evaluates h hw).unique he h.one F.ratio_ge).trans ?_
  rw [Tree.nodes,prod_image (Tree.injective h.one F.ratio_ge hw).injOn,allLegs]
  refine prod_congr rfl fun i _ => ?_
  obtain ⟨z,hz⟩ := Tree.plain_nodes hp (i := w.2 i) (Tree.mem_nodes.mpr ⟨i,rfl⟩)
  rw [ite_eq_left (hp i),hz]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph
end
