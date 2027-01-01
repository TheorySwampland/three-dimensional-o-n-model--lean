module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Clear.Pit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Score
import Mathlib.Tactic.Abel

/-! Bookkeeping of all selected pins in a legal diagram, with disjoint contact balls and the exact test sphere on each. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical

open Network.Flow.Room (Cut Proper Inside Enclosure LocalAt socket)
open Network.Flow.Mark.Tree (nodes mem_nodes)
variable {κ T : Type} {F : Network.Flow.Frame κ} {N : Tuning κ} {q g : Sphere}
    {w v : Family} {n : ℕ} {a : Fin w.1} {y : Point 2}

open Network.Flow.Joint.Density (pointSet indexed tipAt)
open Flow.Room (slot_eq)
open Filter MeasureTheory
open Flow.Mark (Leg)
open scoped Classical
variable {ι : Type}

open Flow.Room (radial_pos triangle)
open Insertion.Tree.Route.Clear (pit_le contact_le)
variable (hf : Fit F) (hw : Proper F w) {j : Fin w.1}

structure Pins (w : Family) (ι : Type) where
  pos : ι ↪ Fin w.1
  plain : ∀ i, (w.2 (pos i)).marks = 0

def original (w : Family) : Pins w (pointSet w) :=
  ⟨⟨index w,index_injective w⟩,pin_index⟩

def tips (F : Network.Flow.Frame κ) (k : Bool) (i : Fin F.ends.count) (p : Hulled) :
    Pins (Motor.capped F k i p) (Fin (Motor.word F k i).size) where
  pos := ⟨Fin.natAdd p.1.1,fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))⟩
  plain j := by
    change (Fin.append p.1.2 ((Motor.word F k i).at F.ends.unit p.2).2 (Fin.natAdd p.1.1 j)).marks = _
    erw [Fin.append_right]
    rfl

variable [Fintype ι] (e : Pins w ι)

def Pins.unit (e : Pins w ι) (i : ι) := socket (w.2 (e.pos i))

include hf hw in
theorem pin_separated (ha : (w.2 a).marks = 0) (hj : (w.2 j).marks = 0) (h : a ≠ j) :
    Apart F.protect F.ratio.val (w.2 a) (w.2 j) := by
  have hn {x z : Item} (hz : z.marks = 0) : ¬ Within F.protect F.ratio.val x z := by
    have he : z.hole F.protect = 0 := by
      cases z with
      | inl _ => rfl
      | inr z => exact False.elim (Nat.succ_ne_zero _ hz)
    rw [Within,he]
    exact not_lt_of_ge (add_nonneg (radial_pos ..) (mul_pos hf.pos (x.last_pos F.ratio_ge)).le)
  exact (hw.legal h).resolve_right (not_or.mpr ⟨hn hj,hn ha⟩)

omit [Fintype ι] in
include hf hw in
theorem disjoint_pin (N : Tuning κ) :
    Pairwise (fun i j => Disjoint (holes F N e.unit i) (holes F N e.unit j)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun z hi hj => ?_
  have h := pin_separated hf hw (e.plain i) (e.plain j) (e.pos.injective.ne hij)
  have hs := contact_le (N := N) (y := z) (x := w.2 (e.pos i)) hf (le_of_lt hi)
  have ht := contact_le (N := N) (y := z) (x := w.2 (e.pos j)) hf (le_of_lt hj)
  rw [radius_flip] at hs
  exact h.not_ge ((triangle _ z _).trans (add_le_add hs ht))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
