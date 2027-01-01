module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Number

/-! Every forest state and every parent product is complete with respect to the finite set of marks. The root and edge readings then sum to the full response. -/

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

open Network.Flow (markSphere Legal)
open Network.Flow.Room (markSet mem_markSet pair_mark slot_eq)
open Network.Flow.Mark.Tree (nodes mem_nodes product branch_induction mem_children)

def marks (B : Spacing) (O : Family) : Finset Sphere :=
  (markSet O).image (markSphere B O)

theorem member (B : Spacing) (hi : i ∈ nodes O) (hn : n < i.marks) :
    i.sphere B n ∈ marks B O := by
  obtain ⟨a,rfl⟩ := mem_nodes.mp hi
  refine mem_image.mpr ⟨Nat.pair a.val n,mem_markSet.mpr ((pair_mark _ _ _).mpr hn),?_⟩
  rw [markSphere,slot_eq,Nat.unpair_pair]

theorem packet_complete {x : Branch E Sphere} {s : Finset Sphere}
    (hx : x.Complete s) (hs : ∀ j < n, sphere B q j ∈ s) :
    (packet t B y q x n).Complete s := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    exact (t _).wall.complete (hs n (Nat.lt_succ_self _))
      (ih fun j hj => hs j (Nat.lt_succ_of_lt hj)) _

theorem complete_step {x : Branch E Sphere} (hi : i ∈ nodes O)
    (hx : x.Complete (marks B O)) :
    (rule t ℓ B y i x).Complete (marks B O) := by
  rcases i with i|⟨z,r,n⟩
  · exact (Branch.leaf_complete _ _).mul hx
  exact packet_complete (n := n+1) (q := (z,r)) t y hx (fun _ hj => member B hi hj)

theorem complete (h : Ratio A B.val) (O : Family) :
    (forest (rule t ℓ B y) A B.val (nodes O)).Complete (marks B O) := by
  have hs : ∀ i ∈ nodes O, (states (rule t ℓ B y) A B.val (nodes O) i).Complete (marks B O) := by
    refine branch_induction h.one h.large.le fun i hi ih => ?_
    rw [solves _ h.one h.large.le i hi]
    exact complete_step t ℓ y hi (Branch.prod_complete ih)
  exact Branch.prod_complete (fun i hi => hs i (mem_children.mp hi).1)

theorem decomposition (h : Ratio A B.val) (hw : Legal A B.val O.2) (f : Reading E J) :
    let x := forest (rule t ℓ B y) A B.val (nodes O)
    f.total x = f.root x + ∑ j ∈ markSet O, f.edge x (markSphere B O j) := by
  intro x
  rw [f.decomposition x (complete t ℓ y h O),marks,sum_image (mark_injective h hw)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route
end
