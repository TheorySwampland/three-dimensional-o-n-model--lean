module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Hole

/-! Decrease the recorded leg units, leaving the tree and every
marked sphere invariant. The new family uses the original indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open Speed.Depth.Radial.Magnetic.Word
open Diagram (Branch Shape Data)
open Diagram.Forest (children subtree)
variable {κ J : Type} [CommRing J] {F : Frame κ} {v w : Family}
    {s : Shape} {X Y : Data s} {i j : Branch s} {p : Option (Branch s)}
    {t : Leg → Spacing}

def replace (t : Leg → Spacing) (x : Leg) : Leg := (x.1,t x,x.2.2)

def edit (t : Leg → Spacing) : Item → Item := Sum.map (replace t) (id : Point 2 × Spacing × ℕ → _)

def chart (t : Leg → Spacing) (v : Family) : Family := ⟨v.1,edit t ∘ v.2⟩

def update (t : Leg → Spacing) (X : Data s) : Data s := (replace t ∘ X.1,X.2)

def Smaller (t : Leg → Spacing) := ∀ x, (t x).val ≤ x.2.1.val

theorem edit_item (t : Leg → Spacing) (X : Data s) (i : Branch s) :
    Tree.item (update t X) i = edit t (Tree.item X i) := by cases i <;> rfl

theorem edit_nodes (t : Leg → Spacing) (v : Family) :
    Tree.items (update t (Tree.data v)) = Tree.nodes (chart t v) := by
  ext x
  rw [Tree.mem_items,Tree.mem_nodes]
  simp only [edit_item,Tree.item_draw,chart,Function.comp_apply]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  rintro ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := Tree.owner_first (kinds v) i
  exact ⟨j,by rw [hj]⟩

theorem edit_marks (t : Leg → Spacing) (x : Item) : (edit t x).marks = x.marks :=
  by cases x <;> rfl

theorem edit_count (t : Leg → Spacing) (w : Family) :
    count (chart t w).2 = count w.2 := sum_congr rfl fun _ _ => edit_marks t _

variable {x y : Item} {A B : ℝ}

theorem Smaller.last (h : Smaller t) (B : ℝ) (x : Item) :
    (edit t x).last B ≤ x.last B := by
  cases x with
  | inl x => exact h x
  | inr x => exact le_rfl

theorem edit_center (t : Leg → Spacing) (x : Item) : (edit t x).center = x.center :=
  by cases x <;> rfl

theorem edit_hole (t : Leg → Spacing) (A : ℝ) (x : Item) :
    (edit t x).hole A = x.hole A := by cases x <;> rfl

theorem Smaller.within (h : Smaller t) (ha : 1 ≤ A) (hi : Within A B x y) :
    Within A B (edit t x) (edit t y) := by
  rw [Within,edit_center,edit_center,edit_hole]
  exact lt_of_le_of_lt (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (h.last B x) (zero_le_one.trans ha))) hi

theorem Smaller.apart (h : Smaller t) (ha : 1 ≤ A) (hi : Apart A B x y) :
    Apart A B (edit t x) (edit t y) := by
  rw [Apart,edit_center,edit_center]
  exact lt_of_le_of_lt (add_le_add
    (mul_le_mul_of_nonneg_left (h.last B x) (zero_le_one.trans ha))
    (mul_le_mul_of_nonneg_left (h.last B y) (zero_le_one.trans ha))) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! Comparing nested and separated pairs before and after a leg
change. Leg units can shrink, but no pair can change its relation. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open Speed.Depth.Radial.Magnetic.Word
open Diagram (Branch Shape Data)
open Diagram.Forest (children subtree)
variable {κ J : Type} [CommRing J] {F : Frame κ} {v w : Family}
    {s : Shape} {X Y : Data s} {i j : Branch s} {p : Option (Branch s)}
    {t : Leg → Spacing}

variable {A B : ℝ}

theorem Smaller.legal (ht : Smaller t) (ha : 1 ≤ A) (hv : Legal A B v.2) :
    Legal A B (chart t v).2 := by
  intro i j hij
  rcases hv hij with h | h | h
  · exact Or.inl (ht.apart ha h)
  · exact Or.inr (Or.inl (ht.within ha h))
  exact Or.inr (Or.inr (ht.within ha h))

theorem Smaller.reflect (ht : Smaller t) (ha : 1 ≤ A) (hb : 1 ≤ B) (hv : Legal A B v.2)
    (i j : Fin v.1) :
    Within A B (edit t (v.2 i)) (edit t (v.2 j)) ↔ Within A B (v.2 i) (v.2 j) := by
  refine ⟨?_,ht.within ha⟩
  intro h
  by_cases hij : i = j
  · subst i
    exact (lt_irrefl _ (Tree.smaller ha hb h)).elim
  rcases hv hij with hu | hu | hu
  · exact (Tree.exclusion ha hb (ht.apart ha hu) h).elim
  · exact hu
  exact (asymm (Tree.smaller ha hb h) (Tree.smaller ha hb (ht.within ha hu))).elim

theorem Smaller.inject (ht : Smaller t) (ha : 1 ≤ A) (hb : 1 ≤ B) (hv : Legal A B v.2) :
    Function.Injective (Tree.item (update t (Tree.data v))) := by
  intro i j he
  apply Tree.item_injective ha hb hv
  rw [edit_item,edit_item,Tree.item_draw,Tree.item_draw] at he
  rw [Tree.item_draw,Tree.item_draw]
  exact congrArg v.2 (Tree.injective (w := chart t v) ha hb (ht.legal ha hv) he)

theorem Smaller.children_eq (ht : Smaller t) (ha : 1 ≤ A) (hb : 1 ≤ B) (hv : Legal A B v.2)
    (p : Option (Branch (form (kinds v)))) :
    children A B (update t (Tree.data v)) univ p = children A B (Tree.data v) univ p := by
  have he (i j : Branch (form (kinds v))) :
      Diagram.BranchInside A B (update t (Tree.data v)) i j ↔
      Diagram.BranchInside A B (Tree.data v) i j := by
    rw [← Tree.item_within,← Tree.item_within,edit_item,edit_item,Tree.item_draw,Tree.item_draw]
    exact ht.reflect ha hb hv _ _
  ext i
  cases p <;> simp only [Diagram.Forest.mem_children,Diagram.Forest.IsParent,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end
