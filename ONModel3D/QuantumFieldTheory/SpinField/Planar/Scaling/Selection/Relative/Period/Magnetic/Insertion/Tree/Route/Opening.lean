module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.OpeningSet
import Mathlib.Tactic.Linarith

/-! A cut in a legal protected family determines a single path through the enclosing items. The exterior function therefore satisfies the common path identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree

open Finset
open scoped Classical
open Network.Flow (Item Sphere Family Within Free Apart)
open Network.Flow.Mark.Tree (children mem_children child_inside product branch_induction
  position Old plug insertAt nested smaller)

variable {A B : ℝ} {s : Finset Item} {i j : Item} {C : Item → Prop} {p : Option Item}
variable {E : Type} [CommRing E] {g : Sphere}

open Network.Flow.Mark.Tree (nodes mem_nodes hole_bound)
open Network.Flow.Room (Cut triangle)
variable {O : Family} {a : Fin O.1} {n : ℕ}
    (h : Cut A B O g n a)
local notation "C₀" => Network.Flow.Room.Encloses A g

include h

theorem Route.ancestors : Route.Line A B (outer A B O a) C₀ := by
  have hA := h.ratio.one
  have hB := h.ratio.large.le
  have he (i : Item) (hi : i ∈ outer A B O a) : Within A B (O.2 a) i ↔ C₀ i :=
    h.mark.encloses_iff h.ratio (mem_outside h hi).1
  constructor
  · intro i hi j hj hij ci
    exact (he j hj).mp (nested hA hB ((he i hi).mpr ci) hij)
  intro i hi j hj ci cj hne
  have hf : Free A B i j := by
    obtain ⟨l,_,_,rfl⟩ := (member_outer h).mp hi
    obtain ⟨m,_,_,rfl⟩ := (member_outer h).mp hj
    exact h.legal (fun eq => hne (congrArg _ eq))
  rcases hf with ha|hu
  · change Network.Flow.Room.Encloses A g i at ci
    change Network.Flow.Room.Encloses A g j at cj
    rw [Apart] at ha
    rw [Network.Flow.Room.Encloses] at ci cj
    have hp := mul_pos h.ratio.pos g.2.property
    linarith only [ha,ci,cj,hp,hole_bound hA hB i,hole_bound hA hB j,
      triangle i.center g.1 j.center,Network.Flow.radius_flip g.1 j.center]
  exact hu

theorem route (R : Item → (Branch E Sphere) → (Branch E Sphere)) (J : Type) [CommRing J] [Module J E] [IsScalarTower J E E]
    (k : Bool) (hp : ∀ i ∈ outer A B O a, C₀ i → Path J g k (R i))
    (hq : ∀ i ∈ outer A B O a, ¬ C₀ i → ∀ x, Route.Quiet g k x → Route.Quiet g k (R i x)) :
    Path J g k (enclose R A B (outer A B O a) C₀) :=
  (Route.ancestors h).path R J k h.ratio.one h.ratio.large.le hp hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree
end
