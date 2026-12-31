module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Shrink

/-! Split a chosen input from a finite placement by replacing that
input with the empty diagram. Its position in the original ordered
list is immaterial for the evaluation of the marked tree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Place

open Network Network.Flow Finset
open Mark.Tree (nodes_join nodes_scale mem_nodes)
open Placement (place stack)
open Slot (Local Room scale shrinkBy)
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide} {n : ℕ}

theorem stack_mem (w : Fin n → Family) (x : Item) :
    x ∈ Mark.Tree.nodes (stack w) ↔ ∃ i, x ∈ Mark.Tree.nodes (w i) := by
  induction n with
  | zero =>
    rw [stack,mem_nodes]
    exact ⟨fun ⟨i,_⟩ => Fin.elim0 i,fun ⟨i,_⟩ => Fin.elim0 i⟩
  | succ n ih =>
    rw [stack,nodes_join,mem_union,ih]
    constructor
    · rintro (h|⟨i,hi⟩)
      · exact ⟨0,h⟩
      exact ⟨i.succ,hi⟩
    rintro ⟨i,hi⟩
    cases i using Fin.cases with
    | zero => exact Or.inl hi
    | succ i => exact Or.inr ⟨i,hi⟩

def blank (F : Frame κ) (u : ℝ) : Local F u :=
  ⟨Placement.empty,Placement.valid_empty F u⟩

def omitAt (x : Fin n → Local F u) (i : Fin n) := Function.update x i (blank F u)

variable (S : Placement.Layout F u u n) (x : Fin n → Local F u) (i : Fin n)

theorem omitted (a : Item) :
    a ∈ Mark.Tree.nodes (S.assemble (omitAt x i)).val ↔
      ∃ j, j ≠ i ∧ a ∈ Mark.Tree.nodes (S.families x j) := by
  rw [Placement.Layout.assemble,stack_mem]
  constructor
  · rintro ⟨j,hj⟩
    by_cases he : j = i
    · subst j
      rw [Placement.Layout.families,omitAt,Function.update_self,mem_nodes] at hj
      obtain ⟨t,_⟩ := hj
      exact Fin.elim0 t
    exact ⟨j,he,by simpa only [Placement.Layout.families,omitAt,Function.update_of_ne he] using hj⟩
  rintro ⟨j,he,hj⟩
  exact ⟨j,by simpa only [Placement.Layout.families,omitAt,Function.update_of_ne he] using hj⟩

theorem split (w : Local F u) :
    Mark.Tree.nodes (S.assemble (Function.update x i w)).val =
      Mark.Tree.nodes (S.assemble (omitAt x i)).val ∪
        (Mark.Tree.nodes w.val).image (act (S.center i,S.scale i)) := by
  ext a
  rw [mem_union,omitted,← nodes (S.center i,S.scale i)]
  change a ∈ Mark.Tree.nodes (stack _) ↔ _
  rw [stack_mem]
  constructor
  · rintro ⟨j,hj⟩
    by_cases he : j = i
    · subst j
      exact Or.inr (by simpa only [Placement.Layout.families,Function.update_self] using hj)
    exact Or.inl ⟨j,he,by simpa only [Placement.Layout.families,Function.update_of_ne he] using hj⟩
  rintro (⟨j,he,hj⟩ | hj)
  · exact ⟨j,by simpa only [Placement.Layout.families,Function.update_of_ne he] using hj⟩
  exact ⟨i,by simpa only [Placement.Layout.families,Function.update_self] using hj⟩

def frame (m : ℕ) : Sphere := ((scale F m).val • S.center i,scale F m * S.scale i)

theorem rescale (m : ℕ) (a : Item) :
    (act (S.center i,S.scale i) a).scale (scale F m) = act (frame S i m) a := by
  have ht (z : Point 2) : (scale F m).val • ((S.scale i).val • z + S.center i) =
      ((scale F m).val*(S.scale i).val) • z + (scale F m).val • S.center i := by
    rw [smul_add,smul_smul]
  have he (r : Spacing) : scale F m * (S.scale i*r) = scale F m*S.scale i*r :=
    Subtype.ext (mul_assoc _ _ _).symm
  rcases a with ⟨z,r,j⟩|⟨z,r,l⟩
  · exact congrArg Sum.inl (Prod.ext (ht z) (Prod.ext (he r) rfl))
  exact congrArg Sum.inr (Prod.ext (ht z) (Prod.ext (he r) rfl))

variable (h : Room F u η γ) (m : ℕ) (O : Family)

def rest := join O (shrinkBy (scale F m) (S.assemble (omitAt x i)).val)

theorem split_global (w : Local F u) :
    Mark.Tree.nodes (join O (shrinkBy (scale F m)
      (S.assemble (Function.update x i w)).val)) =
      Mark.Tree.nodes (rest S x i m O) ∪
        (Mark.Tree.nodes w.val).image (act (frame S i m)) := by
  rw [rest,nodes_join,nodes_join,nodes_scale,nodes_scale,split,image_union,image_image,union_assoc]
  simp only [Function.comp_def,rescale]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Place
end
