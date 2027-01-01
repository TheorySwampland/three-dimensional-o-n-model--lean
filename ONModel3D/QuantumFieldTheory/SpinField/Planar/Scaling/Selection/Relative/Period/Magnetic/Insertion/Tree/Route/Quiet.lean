module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Line

/-! Products away from the insertion carry no coefficient at the distinguished seam and preserve the outside condition when the point is interior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route

open Finset
open scoped Classical
open Network.Flow (Item Sphere Family Within Free Apart)
open Network.Flow.Mark.Tree (children mem_children child_inside product branch_induction
  position Old plug insertAt nested smaller)

variable {A B : ℝ} {s : Finset Item} {i j : Item} {C : Item → Prop} {p : Option Item}
variable {E : Type} [CommRing E] {g : Sphere} {k : Bool}

def Quiet (g : Sphere) (k : Bool) (x : (Branch E Sphere)) : Prop :=
  x.first g = 0 ∧ x.second g = 0 ∧ (k = true → x.Outside)

theorem Quiet.one : Quiet g k (1 : (Branch E Sphere)) := ⟨rfl,rfl,fun _ => Branch.leaf_outside _⟩

theorem Quiet.mul {x y : (Branch E Sphere)} (hx : Quiet g k x) (hy : Quiet g k y) : Quiet g k (x*y) := by
  refine ⟨?_,?_,fun hk => (hx.2.2 hk).mul (hy.2.2 hk)⟩
  · change x.first g*y.base + x.base*y.first g = 0
    simp [hx.1,hy.1]
  change x.second g*y.base + x.base*y.second g = 0
  simp [hx.2.1,hy.2.1]

theorem Quiet.prod {v : Item → (Branch E Sphere)} (h : ∀ i ∈ s, Quiet g k (v i)) :
    Quiet g k (∏ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact Quiet.one
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

def Fixed (g : Sphere) (k : Bool) (F : (Branch E Sphere) → (Branch E Sphere)) : Prop :=
  Quiet g k (F 1) ∧ ∀ x, F x = F 1

theorem Fixed.prod {v : (Branch E Sphere) → Item → (Branch E Sphere)} (h : ∀ i ∈ s, Fixed g k (fun x => v x i)) :
    Fixed g k (fun x => ∏ i ∈ s, v x i) :=
  ⟨Quiet.prod (fun i hi => (h i hi).1),
    fun x => prod_congr rfl (fun i hi => (h i hi).2 x)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route
end
