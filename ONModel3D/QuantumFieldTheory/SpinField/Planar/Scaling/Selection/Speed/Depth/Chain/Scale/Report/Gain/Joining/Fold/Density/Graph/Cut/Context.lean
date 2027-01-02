module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Merge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Forest.Partition

/-! Compute the exterior of every branch from its siblings and its
parent. Uniqueness of the parent and strict inclusion of child
subtrees give one simultaneous collection for the finite diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut Network Diagram Diagram.Forest
open Cut.Scheme (merge)
open scoped Classical

variable {α β κ : Type} [Fintype κ] {s : Shape} (S : Scheme s α β κ)
    {a b : ℝ} {x : Data s}

def behind (E : Branch s → Program α β) : Option (Branch s) → Program α β
  | none => Program.word 0
  | some (.inl _) => Program.word 0
  | some (.inr i) => exterior (S.wall i) (s.2.2 i + 1) 0 (E (.inr i))

def Routed (a b : ℝ) (x : Data s) (E : Branch s → Program α β) : Prop :=
  ∀ p, ∀ i ∈ children a b x univ p,
    E i = (behind S E p).mul (merge ((children a b x univ p).erase i) (S.branch a b x))

theorem exists_routed (hx : Valid a b x) (ha : 1 < a) (hb : a^2 < b) :
    ∃ E, Routed S a b x E := by
  let height (i : Branch s) := Fintype.card (Branch s) - (subtree a b x univ i).card
  let parent (i : Branch s) := (existsUnique_parent hx ha hb (mem_univ i)).exists.choose
  have hp (i : Branch s) : i ∈ children a b x univ (parent i) :=
    (existsUnique_parent hx ha hb (mem_univ i)).exists.choose_spec
  let rest (i : Branch s) (p : Option (Branch s)) :=
    merge ((children a b x univ p).erase i) (S.branch a b x)
  have step (n : ℕ) : ∃ E : Branch s → Program α β, ∀ i, height i < n →
      ∀ p, i ∈ children a b x univ p → E i = (behind S E p).mul (rest i p) := by
    induction n with
    | zero => exact ⟨fun _ => Program.word 0,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ n ih =>
      obtain ⟨E,hE⟩ := ih
      let F (i : Branch s) := (behind S E (parent i)).mul (rest i (parent i))
      refine ⟨F,?_⟩
      intro i hi p h
      have hpi := (existsUnique_parent hx ha hb (mem_univ i)).unique (hp i) h
      change (behind S E (parent i)).mul (rest i (parent i)) = _
      rw [hpi]
      refine congrArg (fun Q => Program.mul Q (rest i p)) ?_
      cases p with
      | none => rfl
      | some j =>
        have hj := child_subtree_card_lt ha hb h
        have hb' := card_le_univ (subtree a b x univ j)
        have h₀ : height j < n := by unfold height at *; omega
        have h₁ : E j = F j := hE j h₀ (parent j) (hp j)
        cases j with
        | inl => rfl
        | inr => rw [behind,behind,h₁]
  obtain ⟨E,hE⟩ := step (Fintype.card (Branch s)+1)
  exact ⟨E,fun p i hi => hE i (by unfold height; omega) p hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
