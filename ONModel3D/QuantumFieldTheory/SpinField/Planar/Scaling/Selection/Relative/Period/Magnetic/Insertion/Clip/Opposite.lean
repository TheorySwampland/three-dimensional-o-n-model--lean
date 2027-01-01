module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Score
import Mathlib.Tactic.Abel

/-! The exterior-facing and interior-facing domains split at the same radius as their motor caps. -/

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

open Motor (opposite capped hull tip)
open Flow.Room (Margins Pane)
open MeasureTheory

def sector (F : Network.Flow.Frame κ) (N : Tuning κ) (k : Bool) (i : Fin F.ends.count)
    (p : Hulled) := {y | (p,y) ∈ opposite F N k i}

theorem measurable_sector (F : Network.Flow.Frame κ) (N : Tuning κ) (k : Bool)
    (i : Fin F.ends.count) (p : Hulled) :
    MeasurableSet (sector F N k i p) :=
  (Motor.measurableSet_opposite k i).preimage (measurable_const.prodMk measurable_id)

theorem sector_disjoint (F : Network.Flow.Frame κ) (N : Tuning κ)
    (i : Fin F.ends.count) (p : Hulled) :
    Disjoint (sector F N true i p) (tail F N (hull F N p.2)) := by
  refine Set.disjoint_left.mpr fun y h ht => ?_
  have hu := h.1
  rw [ite_eq_left rfl] at hu
  exact hu.2.not_ge ht

theorem half_outside (i : Fin F.ends.count) (w : Family) (g : Sphere) :
    smooth F N (tips F false i (w,g)).unit (half g false) =
      sector F N false i (w,g) := by
  ext y
  simp only [smooth,half,hit,Bool.not_false,decide_eq_true_eq,Pins.unit,tip_pos,sector,
    opposite,Bool.false_eq_true,ite_false,Set.mem_ofPred_eq]
  rfl

theorem half_inside (i : Fin F.ends.count) (hf : Fit F)
    (hp : Slot.Placement F (1/3)) (hm : Margins F N) (hw : Pane F true w g) :
    smooth F N (tips F true i (w,g)).unit (half g true) =
      sector F N true i (w,g) ∪ tail F N (hull F N g) := by
  have hh (y) : y ∈ half g true ↔ g.2.val ≤ radius (y-g.1) :=
    decide_eq_false_iff_not.trans not_lt
  ext y
  constructor
  · rintro ⟨hy,hz⟩
    by_cases ht : y ∈ tail F N (hull F N g)
    · exact Or.inr ht
    refine Or.inl ⟨?_,fun j => ?_⟩
    · rw [ite_eq_left rfl]
      exact ⟨(hh y).mp hy,lt_of_not_ge ht⟩
    have h := hz j
    rw [Pins.unit,tip_pos] at h
    exact h
  rintro (hs|ht)
  · have h := hs.1
    rw [ite_eq_left rfl] at h
    refine ⟨(hh y).mpr h.1,fun j => ?_⟩
    rw [Pins.unit,tip_pos]
    exact hs.2 j
  have h : g.2.val ≤ (hull F N g).2.val :=
    le_mul_of_one_le_left g.2.property.le
      (show 1 ≤ (F.tone N.margin).val from by
        change 1 ≤ F.period ^ (N.margin:ℤ)
        rw [zpow_natCast]
        exact one_le_pow₀ F.period_gt.le)
  exact ⟨(hh y).mpr (h.trans (tail_le ht)),outside hf (hw.enclose hm hf hp i) _ ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
