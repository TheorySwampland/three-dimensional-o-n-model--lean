module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Chain.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Forest.Cost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Make one consistent choice of the terminal report on each branch using the strict decrease of descendant counts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Network Network.Diagram
open Filter Finset Real WordJet PowerSeries
open Arm (Rate Segment Split bill total)
open scoped Classical Topology

variable {s : Shape} {A B θ η : ℝ} {x : Data s}
    {T C r D z q H M ε c δ L : ℝ} {a : Rate} {m n j k : ℕ}

open Network.Diagram.Forest (children subtree roots)

theorem choose_branch (hA : 1 < A) (hB : A^2 < B)
    (X : Branch s → Type)
    (R : ∀ i, (∀ j : ↥(children A B x univ (some i)), X j) → X i → Prop)
    (h : ∀ i f, ∃ a, R i f a) :
    ∃ out : ∀ i, X i, ∀ i, R i (fun j => out j) (out i) := by
  let μ (i : Branch s) := (subtree A B x univ i).card
  let build (i : Branch s) (get : ∀ j, μ j < μ i → X j) :=
    (h i (fun j => get j (Forest.child_subtree_card_lt hA hB j.property))).choose
  let a := (measure μ).wf.fix (C := X) build
  refine ⟨a,fun i => ?_⟩
  have he : a i = build i (fun j _ => a j) := WellFounded.fix_eq _ _ _
  rw [he]
  exact (h i (fun j => a j)).choose_spec

structure Ticket (X : Type) where
  item : X
  w : ℕ → ℝ
  p : ℕ → ℝ

def amount (L : ℝ) {X : Type} (i : Branch s) (t : Ticket X) :=
  price L t.w t.p (tail i)

def familyCost (L C : ℝ) {X : Branch s → Type}
    (D : Finset (Branch s)) (y : ∀ i : D, Ticket (X i)) :=
  C^D.card * ∏ i, amount L i.val (y i)

theorem family_eq (L C : ℝ) {X : Branch s → Type}
    (D : Finset (Branch s)) (y : ∀ i, Ticket (X i)) :
    familyCost L C D (fun i => y i) =
      C^D.card * ∏ i ∈ D, output L (fun j => (y j).w) (fun j => (y j).p) i := by
  unfold familyCost
  rw [← D.prod_attach]
  rfl

theorem receipt {v : Direction} (hA : 1 < A) (hB : A^2 < B)
    (X : Branch s → Type) (ok : ∀ i, Ticket (X i) → Prop)
    (h : ∀ i (y : ∀ j : ↥(children A B x univ (some i)), Ticket (X j)),
      (∀ j, ok j.val (y j)) → ∃ t, ok i t ∧
        Control a.q M ε η (familyCost L a.C (children A B x univ (some i)) y)
          (tail i) t.w t.p)
    (r : ∀ y : ∀ j : ↥(roots A B x univ), Ticket (X j),
      (∀ j, ok j.val (y j)) → ∃ u : Direction, testNorm k D (v-u) ≤ η ∧
        testNorm k D u ≤ M*familyCost L a.C (roots A B x univ) y + η) :
    ∃ u : Direction, testNorm k D (v-u) ≤ η ∧ ∃ w p, Prices A B x a L M ε η (testNorm k D u) w p := by
  let Y i := {t : Ticket (X i) // ok i t}
  let R (i : Branch s) (y : ∀ j : ↥(children A B x univ (some i)), Y j) (t : Y i) :=
    Control a.q M ε η
      (familyCost L a.C (children A B x univ (some i)) (fun j => (y j).val))
      (tail i) t.val.w t.val.p
  have hh (i) (y) : ∃ t, R i y t := by
    obtain ⟨t,ht,hu⟩ := h i (fun j => (y j).val) (fun j => (y j).property)
    exact ⟨⟨t,ht⟩,hu⟩
  obtain ⟨t,ht⟩ := choose_branch hA hB Y R hh
  let f i := (t i).val
  obtain ⟨u,hu,hv⟩ := r (fun j => f j) fun j => (t j).property
  refine ⟨u,hu,fun i => (f i).w,fun i => (f i).p,fun i => ?_,?_⟩
  · have he := ht i
    unfold R at he
    rw [family_eq L a.C _ f] at he
    exact he
  rw [family_eq L a.C _ f] at hv
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
