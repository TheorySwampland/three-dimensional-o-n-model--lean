module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Layout

/-! Read one letter at any stopped site of the private history. At
a leaf the coordinate already stores the letter. At a parent it
stores the full private atom and only its image is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} {m : ℕ} {L : Experiment.Layout m} {b : U → B}

def daughter (L : Experiment.Layout m) (z : ↥L.nodes) (d : ↥(box m)) : L.Index :=
  match z with
  | ⟨(0,x),hx⟩ => .inl (⟨x,(L.base x).mp hx⟩,d)
  | ⟨(i+1,x),hx⟩ => .inr ⟨(i,L.down i x d),L.closed i x hx d⟩

def extract (b : U → B) (w : L.State B U) : L.Index → B
  | .inl x => w (.inl x)
  | .inr x => b (w (.inr x))

def stopped (A : Finset L.Index) (b : U → B) (w : L.State B U) :=
  A.restrict (extract b w)

theorem complete [Nonempty B] (A : Finset L.Index) (h : Function.Surjective b) :
    Function.Surjective (stopped A b) := by
  intro f
  let x (i : L.Index) : B := if hi : i ∈ A then f ⟨i,hi⟩ else Classical.ofNonempty
  let w : L.State B U := fun
    | .inl i => x (.inl i)
    | .inr i => Function.surjInv h (x (.inr i))
  have he : extract b w = x := by
    funext i
    cases i with
    | inl => rfl
    | inr => exact Function.surjInv_eq h _
  refine ⟨w,?_⟩
  rw [stopped,he]
  exact funext fun i => dite_eq_left i.property

theorem common {x y : L.State B U} {i : L.Index} (h : x i = y i) :
    extract b x i = extract b y i := by
  cases i with
  | inl => exact h
  | inr => exact congrArg b h

def feed (b : U → B) (x : L.State B U) (z : ↥L.nodes) : Word B m :=
  fun d => extract b x (daughter L z d)

theorem feed_zero [Nonempty B] (x : L.State B U) {z : Site} (hz : (0,z) ∈ L.nodes) :
    feed b x ⟨(0,z),hz⟩ = L.input x z :=
  (L.input_eq x ((L.base _).mp hz)).symm

theorem feed_succ [Nonempty U] (x : L.State B U) {i : ℕ} {z : Site}
    (hz : (i+1,z) ∈ L.nodes) :
    feed b x ⟨(i+1,z),hz⟩ = L.word b i x z :=
  funext fun d => congrArg b (L.atom_eq x (L.closed _ _ hz d)).symm

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
