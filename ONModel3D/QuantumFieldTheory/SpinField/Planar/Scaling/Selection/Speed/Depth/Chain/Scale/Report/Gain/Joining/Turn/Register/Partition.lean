module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Price

/-! Restricting a marking preserves the actual registered sites.
Choices on disjoint subfamilies glue uniquely, including when
one subfamily is empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open Acceleration
open Acceleration.Register (Packet support size span region)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}


def restrict (h : D ⊆ E) (a : Mark E) : Mark D :=
  fun X => a ⟨X.val,h X.property⟩

theorem restrict_pick (h : D ⊆ E) (a : Mark E) (hX : X ∈ D) :
    pick (restrict h a) X = pick a X := by
  rw [pick,pick,dite_eq_left hX,dite_eq_left (h hX)]
  rfl

theorem restrict_title (h : D ⊆ E) (a : Mark E) (hX : X ∈ D) :
    title m (restrict h a) X = title m a X := by
  rw [title,title,restrict_pick h a hX]

theorem restrict_output (h : D ⊆ E) (a : Mark E) :
    output m (restrict h a) = D.biUnion (title m a) :=
  Finset.biUnion_congr rfl fun _ hi => restrict_title h a hi

def adjoin (a : Mark D) (b : Mark E) : Mark (D ∪ E) :=
  fun X => if h : X.val ∈ D then a ⟨X.val,h⟩
    else b ⟨X.val,(mem_union.mp X.property).resolve_left h⟩

theorem restrict_first (a : Mark D) (b : Mark E) :
    restrict subset_union_left (adjoin a b) = a := by
  funext X
  rw [restrict,adjoin,dite_eq_left X.property]

theorem restrict_second (h : Disjoint D E) (a : Mark D) (b : Mark E) :
    restrict subset_union_right (adjoin a b) = b := by
  funext X
  have hx : X.val ∉ D := fun hx => disjoint_left.mp h hx X.property
  rw [restrict,adjoin,dite_eq_right hx]

def partition (h : Disjoint D E) : Mark (D ∪ E) ≃ Mark D × Mark E where
  toFun c := (restrict subset_union_left c,restrict subset_union_right c)
  invFun p := adjoin p.1 p.2
  left_inv c := by
    funext X
    simp only [adjoin,restrict]
    split <;> rfl
  right_inv p := Prod.ext (restrict_first _ _) (restrict_second h _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
