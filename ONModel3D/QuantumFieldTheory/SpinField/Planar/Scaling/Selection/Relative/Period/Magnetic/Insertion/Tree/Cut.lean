module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.OpeningSet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Surround
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Wrap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Evaluate a marked family, either half of a cut and the diagram with the mark removed in a common exterior. This works for both the ordinary state and the insertion state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree

open Finset
open scoped Classical

variable {E J ι κ : Type} [CommRing E]

open Network.Flow (Item Family Within Apart Free Legal)
open Network.Flow.Mark.Tree (nodes children mem_children product branch_induction
  Solves Evaluates Encloses Old insertAt plug position nested smaller child_inside)
variable {A B : ℝ} {s : Finset Item} {i j : Item} {X : Type} [CommMonoid X]

open Network.Flow (Sphere innerPart outerPart unmark lowSet highSet lowItem highItem)
open Network.Flow.Mark.Tree (mem_nodes nodes_join injective)
variable {O : Family} {g : Sphere} {k : ℕ} {a : Fin O.1}
    (h : Network.Flow.Room.Cut A B O g k a)

open Network.Flow.Mark.Tree (wrapped)
open Network.Flow.Room (Small)
variable (R : Item → X → X)
local notation "C₀" => Network.Flow.Room.Encloses A g
local notation "Γ" => enclose R A B (outer A B O a) C₀
local notation "Y" => forest R A B (inner A B O a)

def belowChain (B : ℝ) (g : Sphere) (i : Item) (x : X) :=
  if (g,i) ∈ lowSet then R (lowItem B g i) x else x

def aboveChain (B : ℝ) (hb : 0 < B) (g : Sphere) (i : Item) (x : X) :=
  if (g,i) ∈ highSet B then R (highItem B hb g i) x else x

include h

theorem original : forest R A B (nodes O) = Γ (R (O.2 a) Y) := by
  have hA := h.ratio.one
  have hB := h.ratio.large.le
  rw [complete_nodes A B O a,graft R hA hB (opening_whole h)]
  exact congrArg Γ (wrapped hA hB (fun _ hj => (mem_filter.mp hj).2)
    (evaluates _ hA hB) (evaluates _ hA hB))

theorem lower : forest R A B (nodes (innerPart B g O)) = belowChain R B g (O.2 a) Y := by
  rw [nodes_inner h,belowChain]
  split
  · rw [union_comm]
    exact wrapped h.ratio.one h.ratio.large.le
      (fun _ hj => h.mark.inside_low A (mem_filter.mp hj).2)
      (evaluates _ h.ratio.one h.ratio.large.le) (evaluates _ h.ratio.one h.ratio.large.le)
  rw [union_empty]

theorem upper {t : Finset Item} (ht : ∀ i ∈ t, Small A B g i) :
    forest R A B (nodes (outerPart B h.ratio.base g O) ∪ t) =
      Γ (aboveChain R B h.ratio.base g (O.2 a) (forest R A B t)) := by
  have hA := h.ratio.one
  have hB := h.ratio.large.le
  rw [nodes_outer h,aboveChain,union_assoc]
  split
  · rename_i hh
    rw [graft R hA hB (union_opening (opening_high h hh) (opening_small h ht))]
    exact congrArg Γ (wrapped hA hB
      (fun j hj => (ht j hj).within (h.mark.high_encloses h.ratio hh))
      (evaluates _ hA hB) (evaluates _ hA hB))
  rw [empty_union,graft R hA hB (opening_small h ht)]

theorem dropped :
    forest R A B (nodes (unmark B h.ratio.base g O)) =
      Γ (aboveChain R B h.ratio.base g (O.2 a) (belowChain R B g (O.2 a) Y)) := by
  have ht (i) (hi : i ∈ nodes (innerPart B g O)) : Small A B g i := by
    obtain ⟨l,rfl⟩ := mem_nodes.mp hi
    exact (h.inside l).smallAt h.ratio
  rw [unmark,nodes_join,union_comm,upper h R ht,lower h R]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree
end
