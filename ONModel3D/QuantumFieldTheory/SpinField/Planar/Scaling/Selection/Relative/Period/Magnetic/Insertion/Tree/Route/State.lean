module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Parent

/-! The states on the ancestral chain transport all three readings. The states away from it are fixed as the inserted branch varies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route

open Finset
open scoped Classical
open Network.Flow (Item Sphere Family Within Free Apart)
open Network.Flow.Mark.Tree (children mem_children child_inside product branch_induction
  position Old plug insertAt nested smaller)

variable {A B : ℝ} {s : Finset Item} {i j : Item} {C : Item → Prop} {p : Option Item}
variable {E : Type} [CommRing E] {g : Sphere}

variable (R : Item → (Branch E Sphere) → (Branch E Sphere)) (J : Type) [CommRing J] [Module J E] [IsScalarTower J E E]
    (k : Bool)

variable (h : Line A B s C) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hp : ∀ i ∈ s, C i → Path J g k (R i))
    (hq : ∀ i ∈ s, ¬ C i → ∀ x, Quiet g k x → Quiet g k (R i x))

include h hA hB hp hq

theorem Line.reads : ∀ i ∈ s, ReadsAt J C g k (fun x => states (plug A B s C R x) A B s) i := by
  refine branch_induction hA hB fun i hi ih => ?_
  let P (x : (Branch E Sphere)) := product A B s ((fun x => states (plug A B s C R x) A B s) x) (some i) * insertAt A B s C x (some i)
  have he : (fun x => (fun x => states (plug A B s C R x) A B s) x i) = R i ∘ P := by
    funext x
    exact solves (plug A B s C R x) hA hB i hi
  unfold ReadsAt
  rw [he]
  constructor
  · intro ci
    have ho : Old s (some i) := fun j hj => (Option.some.inj hj) ▸ hi
    have hc : ∀ j, some i = some j → C j := fun j hj => (Option.some.inj hj) ▸ ci
    exact (hp i hi ci).comp (h.parent hA hB ho hc ih)
  intro ci
  have ht : Fixed g k P := h.other hi ci ih
  exact ⟨hq i hi ci (P 1) ht.1,fun x => congrArg (R i) (ht.2 x)⟩

theorem Line.path : Path J g k (enclose R A B s C) := by
  have hv := h.reads R J k hA hB hp hq
  exact h.parent hA hB (p := none) (fun _ he => nomatch he) (fun _ he => nomatch he)
    (v := (fun x => states (plug A B s C R x) A B s)) (fun i hi => hv i (mem_children.mp hi).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route
end
