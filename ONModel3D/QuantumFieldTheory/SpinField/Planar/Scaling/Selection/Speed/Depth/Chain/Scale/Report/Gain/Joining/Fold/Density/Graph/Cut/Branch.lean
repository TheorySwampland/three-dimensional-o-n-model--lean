module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Context

/-! Peel a chain of marks and then send the closed variation into
one child. The interior at a mark contains all its children and all
earlier marks of this chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut Network Diagram Diagram.Forest WordJet
open Cut.Scheme (merge)
open Cut.Wall (packet)
open scoped Classical

variable {α β κ : Type} [Fintype κ] {s : Shape} (S : Scheme s α β κ)
    (a b : ℝ) (x : Data s) (E : Branch s → Program α β) (u v : Slot α β → Direction)

def lower (i : Chain s) (l : ℕ) :=
  packet (S.wall i)
    (merge (children a b x univ (some (.inr i))) (S.branch a b x)) l

def upper (i : Chain s) (l : ℕ) :=
  exterior (S.wall i) (s.2.2 i+1) (l+1) (E (.inr i))

def piece : Branch s → Direction
  | .inl _ => 0
  | .inr i => ∑ l ∈ range (s.2.2 i+1),
      edge u v (S.wall i l) (upper S E i l) (lower S a b x i l)

variable {S a b x E} (h : Routed S a b x E)

include h in
theorem Routed.closed_group (p : Option (Branch s)) :
    closed u v (merge (children a b x univ p) (S.branch a b x)) (behind S E p) =
      ∑ i ∈ children a b x univ p, closed u v (S.branch a b x i) (E i) := by
  rw [closed_merge]
  exact sum_congr rfl fun i hi => congrArg (closed u v (S.branch a b x i)) (h p i hi).symm

include h in
theorem Routed.closed_branch (ha : 1 < a) (hb : a^2 < b)
    (hw : ∀ i l, Plain (S.wall i l)) (i : Branch s) :
    closed u v (S.branch a b x i) (E i) = piece S a b x E u v i +
      ∑ j ∈ children a b x univ (some i), closed u v (S.branch a b x j) (E j) := by
  rw [congrFun (S.branch_eq ha hb x) i]
  cases i with
  | inl z =>
    rw [Scheme.step,closed_word,piece,no_child_leg ha hb z,sum_empty,add_zero]
  | inr i =>
    rw [Scheme.step,closed_packet _ _ _ _ (fun l _ => hw i l),add_comm,
      ← h.closed_group u v (some (.inr i))]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
