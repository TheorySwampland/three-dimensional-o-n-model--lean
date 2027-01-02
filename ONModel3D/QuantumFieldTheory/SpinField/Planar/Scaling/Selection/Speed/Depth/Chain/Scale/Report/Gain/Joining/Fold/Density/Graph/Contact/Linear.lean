module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Line

/-! The exterior action is linear in the replacement. At a parent only the child on the insertion path varies, and every sibling contributes its fixed state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (packet erase)
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ)

open Flow.Mark.Tree (children mem_children child_inside product branch_induction
  position Old plug insertAt)
open Letter.Period.Magnetic.Insertion.Tree (states solves enclose)
open Letter.Period.Magnetic.Insertion.Tree.Route (Line quiet_children)

variable {A B : ℝ} {s : Finset Item} {C : Item → Prop} {p : Option Item}
    {v : Space J → Item → Space J} {i : Item}

def At (C : Item → Prop) (v : Space J → Item → Space J) (i : Item) : Prop :=
  (C i → ∃ R : Module.End J (Space J), ∀ x, v x i = R x) ∧
  (¬ C i → ∀ x, v x i = v 1 i)

omit [Algebra ℝ J] in
theorem parent (h : Line A B s C) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hp : Old s p) (hc : ∀ a, p = some a → C a)
    (hv : ∀ i ∈ children A B s p, At C v i) :
    ∃ R : Module.End J (Space J),
      ∀ x, product A B s (v x) p * insertAt A B s C x p = R x := by
  by_cases ht : position A B s C p
  · refine ⟨LinearMap.mul J _ (product A B s (v 1) p),fun x => ?_⟩
    rw [insertAt,ite_eq_left ht]
    exact congrArg (· * x) (prod_congr rfl fun i hi => (hv i hi).2 (quiet_children ht hi) x)
  obtain ⟨i,hi,ci⟩ := h.next hA hB hp hc ht
  obtain ⟨U,hU⟩ := (hv i hi).1 ci
  let t := (children A B s p).erase i
  refine ⟨(LinearMap.mul J _ (∏ j ∈ t, v 1 j)).comp U,fun x => ?_⟩
  rw [insertAt,ite_eq_right ht,mul_one,product,← prod_erase_mul _ _ hi,hU]
  refine congrArg (· * U x) (prod_congr rfl fun j hj => ?_)
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  exact (hv j hj).2 (h.single hi hj ci hne) x

omit [Algebra ℝ J] in
theorem enclosure (h : Line A B s C) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (r : Item → Space J → Space J)
    (hr : ∀ i, ∃ U : Module.End J (Space J), ∀ x, r i x = U x) :
    ∃ R : Module.End J (Space J), ∀ x, enclose r A B s C x = R x := by
  let v := fun x => states (plug A B s C r x) A B s
  have hv : ∀ i ∈ s, At C v i := by
    refine branch_induction hA hB fun i hi ih => ?_
    have hr' (x) : v x i =
        r i (product A B s (v x) (some i) * insertAt A B s C x (some i)) :=
      solves (plug A B s C r x) hA hB i hi
    constructor
    · intro ci
      obtain ⟨U,hU⟩ := hr i
      obtain ⟨V,hV⟩ := parent h hA hB (p := some i)
        (fun _ e => Option.some.inj e ▸ hi) (fun _ e => Option.some.inj e ▸ ci) ih
      exact ⟨U.comp V,fun x => by rw [hr',hU,hV]; rfl⟩
    intro ci x
    have ht : ¬position A B s C (some i) := fun hp => ci hp.2.1
    rw [hr' x,hr' 1,insertAt,insertAt,ite_eq_right ht,ite_eq_right ht,mul_one,mul_one]
    refine congrArg (r i) (prod_congr rfl fun j hj => ?_)
    exact (ih j hj).2 (fun cj => ci (h.up j (mem_children.mp hj).1 i hi
      (child_inside hj) cj)) x
  exact parent h hA hB (p := none) (v := v) (fun _ e => nomatch e) (fun _ e => nomatch e)
    (fun i hi => hv i (mem_children.mp hi).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end
