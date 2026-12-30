module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Forest.Cost

/-! Choose the legs and the two template families before issuing any
valuation. The expanded program follows the containment forest and has
the same choices at the actual, predicted and moving readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut

open Finset Network.Diagram
open Network.Diagram.Forest (children subtree roots)
open scoped Classical

variable {s : Shape} {α β κ : Type} [Fintype κ] {A B : ℝ} {x : Data s}

structure Scheme (s : Shape) (α β κ : Type) where
  leg : Leg s → α
  wall : Chain s → ℕ → Wall α β κ

namespace Scheme

variable (S : Scheme s α β κ)

def merge (D : Finset (Branch s)) (P : Branch s → Program α β) :=
  Program.join (fun i : D => P i.val)

theorem merge_congr {D : Finset (Branch s)} {P Q : Branch s → Program α β}
    (h : ∀ i ∈ D, P i = Q i) : merge D P = merge D Q :=
  congrArg Program.join (funext (fun i : D => h i.val i.property))

theorem value_merge {K : Type*} [CommRing K] (c : ℝ →+* K) (f : α → K)
    (g : Slot α β → K) (D : Finset (Branch s)) (P : Branch s → Program α β) :
    Program.value c f g (merge D P) = ∏ i ∈ D, Program.value c f g (P i) := by
  rw [merge,Program.value_join]
  exact D.prod_attach (fun i => Program.value c f g (P i))

def step (A B : ℝ) (x : Data s) (P : Branch s → Program α β) :
    Branch s → Program α β
  | .inl i => Program.word {S.leg i}
  | .inr i => Wall.packet (S.wall i) (merge (children A B x univ (some (.inr i))) P) (s.2.2 i+1)

def build (A B : ℝ) (x : Data s) : ℕ → Branch s → Program α β
  | 0 => fun _ => Program.word 0
  | n+1 => S.step A B x (build A B x n)

theorem stable (hA : 1 < A) (hB : A^2 < B) (n : ℕ) (i : Branch s)
    (hi : (subtree A B x univ i).card ≤ n) :
    S.build A B x (n+1) i = S.build A B x n i := by
  induction n generalizing i with
  | zero =>
    have hi' : i ∈ subtree A B x univ i :=
      Forest.mem_subtree.mpr ⟨mem_univ _,Or.inl rfl⟩
    exact (not_lt_of_ge hi (card_pos.mpr ⟨i,hi'⟩)).elim
  | succ n ih =>
    cases i with
    | inl i => rfl
    | inr i =>
      have hm : merge (children A B x univ (some (.inr i))) (S.build A B x (n+1)) =
          merge (children A B x univ (some (.inr i))) (S.build A B x n) := by
        refine merge_congr fun j hj => ih j ?_
        exact Nat.le_of_lt_succ ((Forest.child_subtree_card_lt hA hB hj).trans_le hi)
      exact congrArg (fun P => Wall.packet (S.wall i) P (s.2.2 i+1)) hm

def branch (A B : ℝ) (x : Data s) := S.build A B x (Fintype.card (Branch s))

theorem branch_eq (hA : 1 < A) (hB : A^2 < B) (x : Data s) :
    S.branch A B x = S.step A B x (S.branch A B x) :=
  funext fun i => (S.stable hA hB _ i (card_le_univ _)).symm

def program (A B : ℝ) (x : Data s) := merge (roots A B x univ) (S.branch A B x)

end Scheme

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut
end
