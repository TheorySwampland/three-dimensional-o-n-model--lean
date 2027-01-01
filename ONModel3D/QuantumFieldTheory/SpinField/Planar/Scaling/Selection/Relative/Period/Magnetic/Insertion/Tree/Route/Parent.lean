module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Quiet

/-! A parent multiplies the unique active child by the product of its other children. At the insertion site the variable itself plays the role of the child. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route

open Finset
open scoped Classical
open Network.Flow (Item Sphere Family Within Free Apart)
open Network.Flow.Mark.Tree (children mem_children child_inside product branch_induction
  position Old plug insertAt nested smaller)

variable {A B : ℝ} {s : Finset Item} {i j : Item} {C : Item → Prop} {p : Option Item}
variable {E J : Type} [CommRing E] [CommRing J] [Module J E] [IsScalarTower J E E]
    {g : Sphere} {k : Bool}

def ReadsAt (J : Type) [CommRing J] [Module J E] (C : Item → Prop) (g : Sphere)
    (k : Bool) (v : (Branch E Sphere) → Item → (Branch E Sphere)) (i : Item) : Prop :=
  (C i → Path J g k (fun x => v x i)) ∧ (¬ C i → Fixed g k (fun x => v x i))

variable {v : (Branch E Sphere) → Item → (Branch E Sphere)}

theorem Line.parent (h : Line A B s C) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hp : Old s p) (hc : ∀ a, p = some a → C a)
    (hv : ∀ i ∈ children A B s p, ReadsAt J C g k v i) :
    Path J g k (fun x => product A B s (v x) p * insertAt A B s C x p) := by
  by_cases ht : position A B s C p
  · have hy : Fixed g k (fun x => product A B s (v x) p) :=
      Fixed.prod (v := v) fun i hi => (hv i hi).2 (quiet_children ht hi)
    have he : (fun x => product A B s (v x) p * insertAt A B s C x p) =
        (product A B s (v 1) p * ·) := by
      funext x
      rw [insertAt,ite_eq_left ht]
      exact congrArg (· * x) (hy.2 x)
    rw [he]
    exact Path.left hy.1.2.2 hy.1.1 hy.1.2.1
  obtain ⟨i,hi,ci⟩ := h.next hA hB hp hc ht
  let t := (children A B s p).erase i
  have hy : Fixed g k (fun x => ∏ j ∈ t, v x j) := by
    refine Fixed.prod (v := v) fun j hj => ?_
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    exact (hv j hj').2 (h.single hi hj' ci hne)
  have he : (fun x => product A B s (v x) p * insertAt A B s C x p) =
      ((∏ j ∈ t, v 1 j) * ·) ∘ (fun x => v x i) := by
    funext x
    rw [insertAt,ite_eq_right ht,mul_one,product,← prod_erase_mul _ _ hi]
    exact congrArg (· * v x i) (hy.2 x)
  rw [he]
  exact (Path.left hy.1.2.2 hy.1.1 hy.1.2.1).comp ((hv i hi).1 ci)

omit [IsScalarTower J E E] in
theorem Line.other (h : Line A B s C) (hi : i ∈ s) (ci : ¬ C i)
    (hv : ∀ j ∈ children A B s (some i), ReadsAt J C g k v j) :
    Fixed g k (fun x => product A B s (v x) (some i) * insertAt A B s C x (some i)) := by
  have ht : ¬position A B s C (some i) := fun hp => ci hp.2.1
  simp only [insertAt,ite_eq_right ht,mul_one]
  exact Fixed.prod (v := v) fun j hj => (hv j hj).2 (fun cj =>
    ci (h.up j (mem_children.mp hj).1 i hi (child_inside hj) cj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route
end
