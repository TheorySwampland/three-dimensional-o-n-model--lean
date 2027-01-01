module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Discard

/-! A previous shell can keep both its exact spins and the entire private subtrees it used. Disjoint subtrees do not create new terms crossing a later cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset MeasureTheory StatisticalMechanics NonGaussian
open Frontier (Bounded Ordered)
open Raw (Draw Evidence Panel Pair Weight)
open Raw.Exchange (Access patch Aligned splice Fits Carries)
open Delete (Knows Neutral shrink)
open Shield.Tree (Balls)
open March (Zone Closed)
open scoped Classical ENNReal

variable {I : Type} {A : I → Type} {Λ S : Finset Site} {R P : Finset I}
    {i j : I} {B : Board Λ A} {x y z : Draw Λ (∀ i, A i)}
    {D F : Evidence (∀ i, A i)}

structure Scope (B : Board Λ A) where
  cells : Finset I
  spins : Finset Site
  branch : ∀ i ∈ cells, ∀ j, B.child i j → j ∈ cells
  raw : ∀ i ∈ cells, ∀ j, B.raw i j → j.val ∈ spins

namespace Scope

variable (u : Scope B)

def read : Evidence (∀ i, A i) where
  pins := u.spins
  code x y := ∀ j ∈ u.cells, x j = y j
  equiv := ⟨fun _ _ _ => rfl,fun h j hj => (h j hj).symm,
    fun h g j hj => (h j hj).trans (g j hj)⟩

def prior (D : Evidence (∀ i, A i)) := D.join u.read

theorem more (D : Evidence (∀ i, A i)) : D.Adds (u.prior D) := D.left _

structure Outside (u : Scope B) (S : Finset Site) (R : Finset I) : Prop where
  pins : Disjoint u.spins S
  atoms : Disjoint u.cells R

variable {u}

theorem Outside.keep (h : u.Outside S R) (x y : ∀ i, A i) :
    u.read.code x (patch R x y) :=
  fun _ hj => (ite_eq_right (disjoint_left.mp h.atoms hj)).symm

theorem Outside.access (h : u.Outside S R) (hd : Access (Λ := Λ) D F S R) :
    Access (Λ := Λ) (u.prior D) F S R := by
  refine ⟨fun i hi he => hd.pins i hi ?_,fun x y he => ⟨hd.code _ _ he,h.keep _ _⟩⟩
  exact (mem_union.mp he).resolve_right (disjoint_right.mp h.pins hi)

theorem Outside.extend (h : u.Outside S R) (hc : (shrink B P).Cross S R x y) :
    (shrink B (P ∪ u.cells)).Cross S R x y := by
  constructor
  · intro i j he hj
    rcases mem_union.mp he.1 with hi|hi
    · exact hc.letters i j ⟨hi,he.2⟩ hj
    exact (hj (iff_of_false (disjoint_left.mp h.atoms hi)
      (disjoint_left.mp h.atoms (u.branch i hi j he.2)))).elim
  intro i j he hj
  rcases mem_union.mp he.1 with hi|hi
  · exact hc.raw i j ⟨hi,he.2⟩ hj
  exact (hj (iff_of_false (disjoint_left.mp h.atoms hi)
    (disjoint_left.mp h.pins (u.raw i hi j he.2)))).elim

end Scope

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
