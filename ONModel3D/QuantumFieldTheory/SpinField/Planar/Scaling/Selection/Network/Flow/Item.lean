module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume.Similarity
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Items of a diagram and the pairwise condition under which a family of
items can be read as one diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)

/-- A magnetic point with its own unit, or a concentric chain of marked
spheres with its first radius and the number of further spheres. -/
abbrev Item := (Point 2 × Spacing × Fin 2) ⊕ (Point 2 × Spacing × ℕ)

namespace Item

def center : Item → Point 2 := Sum.elim (fun x => x.1) fun x => x.1

/-- The smallest scale of an item. -/
def first : Item → ℝ := Sum.elim (fun x => x.2.1.val) fun x => x.2.1.val

/-- The largest scale of an item. -/
def last (B : ℝ) : Item → ℝ := Sum.elim (fun x => x.2.1.val) fun x => x.2.1.val * B^x.2.2

/-- The radius of the hole of an item. -/
def hole (A : ℝ) : Item → ℝ := Sum.elim (fun _ => 0) fun x => x.2.1.val / A

def marks : Item → ℕ := Sum.elim (fun _ => 0) fun x => x.2.2 + 1

theorem measurable_center : Measurable center := measurable_fst.sumElim measurable_fst

theorem measurable_first : Measurable first :=
  (measurable_subtypeVal.comp (measurable_fst.comp measurable_snd)).sumElim
    (measurable_subtypeVal.comp (measurable_fst.comp measurable_snd))

theorem measurable_last (B : ℝ) : Measurable (last B) := by
  refine (measurable_subtypeVal.comp (measurable_fst.comp measurable_snd)).sumElim ?_
  refine (measurable_subtypeVal.comp (measurable_fst.comp measurable_snd)).mul ?_
  exact (measurable_from_nat (f := fun n => B^n)).comp (measurable_snd.comp measurable_snd)

theorem measurable_hole (A : ℝ) : Measurable (hole A) :=
  measurable_const.sumElim
    ((measurable_subtypeVal.comp (measurable_fst.comp measurable_snd)).div_const A)

theorem measurable_marks : Measurable marks :=
  measurable_const.sumElim ((measurable_from_nat (f := fun n => n+1)).comp
    (measurable_snd.comp measurable_snd))

theorem first_pos (x : Item) : 0 < x.first := by
  cases x with
  | inl x => exact x.2.1.property
  | inr x => exact x.2.1.property

theorem first_le {B : ℝ} (hB : 1 ≤ B) (x : Item) : x.first ≤ x.last B := by
  cases x with
  | inl x => exact le_rfl
  | inr x => exact le_mul_of_one_le_right x.2.1.property.le (one_le_pow₀ hB)

theorem last_pos {B : ℝ} (hB : 1 ≤ B) (x : Item) : 0 < x.last B := x.first_pos.trans_le (first_le hB x)

theorem hole_le {A : ℝ} (hA : 1 ≤ A) (x : Item) : x.hole A ≤ x.first := by
  cases x with
  | inl x => exact x.2.1.property.le
  | inr x => exact div_le_self x.2.1.property.le hA

end Item

/-- The protected balls of two items are separate. -/
def Apart (A B : ℝ) (x y : Item) : Prop :=
  A * x.last B + A * y.last B < radius (x.center - y.center)

/-- The protected ball of the first item lies in the hole of the second. -/
def Within (A B : ℝ) (x y : Item) : Prop :=
  radius (x.center - y.center) + A * x.last B < y.hole A

/-- Two items can be in one diagram. -/
def Free (A B : ℝ) (x y : Item) : Prop := Apart A B x y ∨ Within A B x y ∨ Within A B y x

variable {A B : ℝ} {ι κ : Type*}

theorem radius_flip (x y : Point 2) : radius (x - y) = radius (y - x) := by
  rw [← Volume.dist_center,dist_comm,Volume.dist_center]

theorem Free.symm {x y : Item} (h : Free A B x y) : Free A B y x := by
  rcases h with h | h | h
  · refine Or.inl ?_
    unfold Apart at *
    rwa [radius_flip,add_comm]
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- A family of items which can be read as one diagram. -/
def Legal (A B : ℝ) (x : ι → Item) : Prop := Pairwise fun i j => Free A B (x i) (x j)

theorem Legal.comp {x : ι → Item} (h : Legal A B x) {f : κ → ι} (hf : Function.Injective f) :
    Legal A B (x ∘ f) := fun _ _ hij => h (hf.ne hij)

theorem Legal.sum {x : ι → Item} {y : κ → Item} (hx : Legal A B x) (hy : Legal A B y)
    (h : ∀ i k, Free A B (x i) (y k)) : Legal A B (Sum.elim x y) := by
  rintro (i | i) (j | j) hij
  · exact hx fun he => hij (congrArg Sum.inl he)
  · exact h i j
  · exact (h j i).symm
  · exact hy fun he => hij (congrArg Sum.inr he)

theorem measurable_radius : Measurable (radius : Point 2 → ℝ) :=
  OrderedPhase.Flat.continuous_radius.measurable

theorem measurableSet_free (A B : ℝ) : MeasurableSet {p : Item × Item | Free A B p.1 p.2} := by
  have hd : Measurable fun p : Item × Item => radius (p.1.center - p.2.center) :=
    measurable_radius.comp ((Item.measurable_center.comp measurable_fst).sub
      (Item.measurable_center.comp measurable_snd))
  have h₁ : Measurable fun p : Item × Item => A * p.1.last B :=
    ((Item.measurable_last B).comp measurable_fst).const_mul A
  have h₂ : Measurable fun p : Item × Item => A * p.2.last B :=
    ((Item.measurable_last B).comp measurable_snd).const_mul A
  have h₃ : Measurable fun p : Item × Item => p.1.hole A :=
    (Item.measurable_hole A).comp measurable_fst
  have h₄ : Measurable fun p : Item × Item => p.2.hole A :=
    (Item.measurable_hole A).comp measurable_snd
  have hd' : Measurable fun p : Item × Item => radius (p.2.center - p.1.center) :=
    measurable_radius.comp ((Item.measurable_center.comp measurable_snd).sub
      (Item.measurable_center.comp measurable_fst))
  exact (measurableSet_lt (h₁.add h₂) hd).union
    ((measurableSet_lt (hd.add h₁) h₄).union (measurableSet_lt (hd'.add h₂) h₃))

theorem measurableSet_legal [Countable ι] (A B : ℝ) : MeasurableSet {x : ι → Item | Legal A B x} := by
  have he : {x : ι → Item | Legal A B x} = ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {x | Free A B (x i) (x j)} := by
    ext x
    simp only [mem_iInter]
    exact Iff.rfl
  rw [he]
  refine .iInter fun i => .iInter fun j => .iInter fun _ => ?_
  have hm : Measurable fun x : ι → Item => (x i,x j) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  exact hm (measurableSet_free A B)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
