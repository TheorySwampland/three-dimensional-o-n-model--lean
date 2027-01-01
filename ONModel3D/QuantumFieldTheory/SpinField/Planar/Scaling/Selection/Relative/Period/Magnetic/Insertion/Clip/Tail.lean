module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Pane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Bulk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Score
import Mathlib.Tactic.Abel

/-! Partition the smooth region at the first distant radius. No contact ball reaches that boundary. -/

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

open QFTInfra.Foundation (radius)
open MeasureTheory

theorem outside (hf : Fit F) (hw : Enclosure F w g) (e : Pins w ι)
    (hy : y ∈ tail F N g) (i : ι) :
    F.pit N (e.unit i) ≤ radius (y - (e.unit i).1) := by
  by_contra! h
  have hu := Insertion.Tree.Route.Clear.pit_hit (x := w.2 (e.pos i)) (g := g)
    (y := y) (N := N) hf h.le ((hw.inside _).localAt (Room.of_fit hf))
  rw [hit,decide_eq_true_eq] at hu
  exact hu.not_ge (tail_le hy)

def body (F : Network.Flow.Frame κ) (N : Tuning κ) (w : Family) (g : Sphere) :=
  {y | ((w,g),y) ∈ F.bulkSet N}

theorem measurable_body (F : Network.Flow.Frame κ) (N : Tuning κ) (w : Family) (g : Sphere) :
    MeasurableSet (body F N w g) :=
  (F.measurableSet_bulkSet N).preimage (measurable_const.prodMk measurable_id)

theorem body_disjoint (F : Network.Flow.Frame κ) (N : Tuning κ) (w : Family) (g : Sphere) :
    Disjoint (body F N w g) (tail F N g) :=
  Set.disjoint_left.mpr fun _ h ht => h.1.not_ge ht

theorem whole (N : Tuning κ) (hf : Fit F) (hw : Enclosure F w g) :
    smooth F N (original w).unit Set.univ = body F N w g ∪ tail F N g := by
  ext z
  have hu (i : pointSet w) : (original w).unit i = socket (slot w (Nat.pair i.val 0)) := by
    exact congrArg socket (slot_eq w (index w i) 0).symm
  constructor
  · intro h
    by_cases ht : z ∈ tail F N g
    · exact Or.inr ht
    refine Or.inl ⟨lt_of_not_ge ht,fun m hm => ?_⟩
    have hk := h.2 ⟨m,indexed.mpr hm⟩
    rw [hu] at hk
    exact hk
  rintro (hb|ht)
  · refine ⟨Set.mem_univ _,fun i => ?_⟩
    rw [hu]
    exact hb.2 i.val (indexed.mp i.property)
  exact ⟨Set.mem_univ _,outside hf hw (original w) ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
