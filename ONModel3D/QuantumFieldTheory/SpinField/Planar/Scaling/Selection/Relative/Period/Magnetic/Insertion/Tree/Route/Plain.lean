module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Plain
import Mathlib.Tactic.Linarith

/-! A plain template contributes the product of its magnetic letters. Two separated diagrams have independent forest states. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route

open Finset
open scoped Classical
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Network.Flow (Sphere Item Family Within)
open Network.Flow.Mark (Leg)
open Network.Flow.Mark.Book (sphere)
open Network.Flow.Room (Ratio Inside Outside Encloses)

variable {E J κ : Type} [CommRing E] [CommRing J] [Module J E] [Fintype κ]
    {A : ℝ} {B : Spacing} {q g : Sphere} {k : Bool} {i : Item}
    {n m : ℕ} {O : Family} {a : Fin O.1}
    (t : Sphere → Template E J κ) (ℓ : Leg → E) (y : Point 2)
local notation "X" => Branch E Sphere

open Network.Flow (join unmark innerPart outerPart Plain Legal Apart)
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (Cut Small)
variable {v w : Family}

open Network.Flow.Mark.Tree (flat injective plain_nodes no_inside free_irrefl Insertion)

def word (ℓ : Leg → E) (v : Family) : E := ∏ i, ℓ (v.2 i).pin

def liftLeaf (E : Type) [CommRing E] : E →* Branch E Sphere where
  toFun := Branch.leaf
  map_one' := rfl
  map_mul' x y := by
    change Branch.leaf (x*y) = (⟨x*y,0*y+x*0,0*y+x*0,0*y+x*0,
      fun _ => 0*y+x*0,fun _ => 0*y+x*0⟩ : Branch E Sphere)
    simp [Branch.leaf]

theorem plain (h : Ratio A B.val) (hp : Plain v) (hl : Legal A B.val v.2) :
    value t ℓ A B y v = Branch.leaf (word ℓ v) := by
  have hx := flat (s := nodes v) (A := A) (B := B.val) (rule t ℓ B y)
    (fun i _ => no_inside h.one h.large.le hp i)
  refine (evaluates _ h.one h.large.le).unique hx h.one h.large.le |>.trans ?_
  change _ = liftLeaf E (∏ i, ℓ (v.2 i).pin)
  rw [nodes,prod_image (injective h.one h.large.le hl).injOn,map_prod]
  refine prod_congr rfl fun i _ => ?_
  obtain ⟨z,hz⟩ := plain_nodes hp (i := v.2 i) (mem_nodes.mpr ⟨i,rfl⟩)
  rw [hz,rule,mul_one]
  rfl

theorem separate (h : Ratio A B.val) (ha : ∀ i j, Apart A B.val (v.2 i) (w.2 j)) :
    value t ℓ A B y (join v w) = value t ℓ A B y v * value t ℓ A B y w := by
  have hs : Insertion A B.val (nodes v) (nodes w) (fun _ => False) := by
    have hh (i) (hi : i ∈ nodes v) (j) (hj : j ∈ nodes w) : Apart A B.val i j := by
      obtain ⟨i,rfl⟩ := mem_nodes.mp hi
      obtain ⟨j,rfl⟩ := mem_nodes.mp hj
      exact ha i j
    refine ⟨disjoint_left.mpr (fun i hi hj =>
      free_irrefl h.one h.large.le i (Or.inl (hh i hi i hj))),
      fun i hi j hj => Network.Flow.Room.apart_excludes h (hh i hi j hj),?_⟩
    intro i hi j hj
    rw [iff_false]
    apply Network.Flow.Room.apart_excludes h
    rw [Apart,add_comm,Network.Flow.radius_flip]
    exact hh i hi j hj
  unfold value
  rw [nodes_join,graft _ h.one h.large.le hs]
  exact (encloses _ h.one h.large.le _ _).unique
    ((evaluates _ h.one h.large.le).clear (fun _ _ => id) _) h.one h.large.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route
end
