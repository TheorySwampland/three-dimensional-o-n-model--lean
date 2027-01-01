module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Score
import Mathlib.Tactic.Abel

/-! Enumerate exactly the physical pins used by the motor. The same index controls the nominal count, the cutoff and the compact subtraction. -/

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

def index (w : Family) (i : pointSet w) : Fin w.1 := ⟨i.val,(indexed.mp i.property).1⟩

theorem index_injective (w : Family) : Function.Injective (index w) :=
  fun _ _ h => Subtype.ext (congrArg Fin.val h)

theorem pin_index (i : pointSet w) : (w.2 (index w i)).marks = 0 := by
  rw [← slot_eq w (index w i) 0]
  exact (indexed.mp i.property).2

theorem tip_index (i : pointSet w) : tipAt w i.val = root w (w.2 (index w i)) := by
  rw [← slot_eq w (index w i) 0]
  rfl

def entries (w : Family) := univ.filter (fun i => (w.2 i).marks = 0)

theorem image_entries (w : Family) : univ.image (index w) = entries w := by
  ext i
  rw [entries,mem_image,mem_filter,and_iff_right (mem_univ i)]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact pin_index j
  intro h
  have hv : i.val ∈ pointSet w := indexed.mpr ⟨i.isLt,by rw [slot_eq]; exact h⟩
  exact ⟨⟨i.val,hv⟩,mem_univ _,rfl⟩

theorem cardinality (w : Family) : Fintype.card (pointSet w) = pointCount w := by
  have he : (entries w).card = Fintype.card (pointSet w) := by
    rw [← image_entries,card_image_of_injective _ (index_injective w),card_univ]
  rw [← he,pointCount,Room.sift_card,entries,Finset.card_filter]
  simp only [Set.mem_ofPred_eq]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl

theorem sum_real [AddCommMonoid T] (f : Leg → T) (w : Family) :
    score f w = ∑ i : pointSet w, f (w.2 (index w i)).pin := by
  calc
    _ = ∑ i ∈ entries w, f (w.2 i).pin := by
      rw [entries,sum_filter]
      refine sum_congr rfl fun i _ => ?_
      cases w.2 i with
      | inl x => exact (ite_eq_left (show Item.marks (.inl x) = 0 from rfl)).symm
      | inr x => exact (ite_eq_right (show ¬Item.marks (.inr x) = 0 from Nat.succ_ne_zero _)).symm
    _ = _ := by
      rw [← image_entries,sum_image (index_injective w).injOn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
