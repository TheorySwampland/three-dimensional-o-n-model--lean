module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Husk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Enclosure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Orientation
import Mathlib.Tactic.Linarith

/-! All legal local replacements enter the same opening, even when one or more older chains surround the root. The enclosing items form a single line. -/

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

open Flow.Mark.Tree (nodes mem_nodes Insertion hole_bound free_irrefl)
open Letter.Period.Magnetic.Insertion.Tree.Route (Line)
open Room (ClearAt LocalAt triangle)
open QFTInfra.Foundation (radius)

def surrounds (g : Sphere) (i : Item) := radius (i.center-g.1) + g.2.val < i.hole F.protect

variable {F} {w : Flow.Family} {g : Sphere} {v : Finset Item}
    (hf : Fit F) (hc : ClearAt F w g)

include hf hc

theorem line : Line F.protect F.ratio.val (nodes w) (surrounds F g) := by
  constructor
  · intro i _ j _ hij h
    unfold surrounds at *
    unfold Within at hij
    linarith only [h,hij,hole_bound hf.one F.ratio_ge i,
      triangle j.center i.center g.1,radius_flip i.center j.center]
  intro i hi j hj ci cj hn
  have he : Free F.protect F.ratio.val i j := by
    obtain ⟨k,rfl⟩ := mem_nodes.mp hi
    obtain ⟨l,rfl⟩ := mem_nodes.mp hj
    exact hc.legal (fun h => hn (congrArg _ h))
  rcases he with h|h
  · unfold surrounds at ci cj
    unfold Apart at h
    linarith only [h,ci,cj,(show 0 < g.2.val from g.2.property),hole_bound hf.one F.ratio_ge i,
      hole_bound hf.one F.ratio_ge j,triangle i.center g.1 j.center,radius_flip g.1 j.center]
  exact h

theorem opening (hl : ∀ j ∈ v, LocalAt F.protect F.ratio.val g j) :
    Insertion F.protect F.ratio.val (nodes w) v (surrounds F g) := by
  have h (i) (hi : i ∈ nodes w) : Room.Spared F.protect F.ratio.val g i := by
    obtain ⟨k,rfl⟩ := mem_nodes.mp hi
    exact hc.clear k
  refine ⟨disjoint_left.mpr (fun i hi hj =>
    free_irrefl hf.one F.ratio_ge i ((hl i hj).free (h i hi))),?_,?_⟩
  · intro i hi j hj
    rcases h i hi with h₁|h₁
    · have hh := hl j hj
      unfold LocalAt at hh
      unfold Within
      intro hh'
      linarith only [h₁,hh,hh',hole_bound hf.one F.ratio_ge j,
        mul_pos hf.pos (i.last_pos F.ratio_ge),triangle i.center j.center g.1]
    intro hij
    unfold Within at hij
    have hx := hl j hj
    unfold LocalAt at hx
    linarith only [h₁,hij,hx,Room.radial_pos i.center g.1,Room.radial_pos j.center g.1,Room.radial_pos i.center j.center,
      hole_bound hf.one F.ratio_ge i,hole_bound hf.one F.ratio_ge j]
  intro i hi j hj
  rcases h i hi with h₁|h₁
  · have hh := hl j hj
    unfold LocalAt at hh
    unfold Within surrounds
    constructor
    · intro h₂
      linarith only [h₁,hh,h₂,hole_bound hf.one F.ratio_ge i,
        triangle i.center j.center g.1,radius_flip i.center j.center,
        mul_pos hf.pos (j.last_pos F.ratio_ge)]
    intro h₂
    linarith only [h₁,h₂,(show 0 < g.2.val from g.2.property),hole_bound hf.one F.ratio_ge i]
  have hh := hl j hj
  unfold LocalAt at hh
  refine iff_of_true ?_ h₁
  unfold Within
  linarith only [hh,h₁,triangle j.center g.1 i.center,radius_flip g.1 i.center]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end
