module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Put
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Pair

/-! Evaluate all previous slots first. Both the moving and the retained inputs are then separately measured on their actual supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen

open Finset Network Network.Flow Acceleration
open Support (Space Fiber)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ}
    {X Z : Finset Site} {D V T : Finset (Finset Site)}

open Fair (SlotIndex append Valid)
variable {j k : ℕ} {L : Finset SlotIndex}

variable {f : View F u r → ℝ}

theorem Indexed.test (h : Indexed (append L j T) f) (hl : Fresh L (j+1))
    (x : View F u r) : Test T (fun y => f (put x (j+1) y)) := by
  refine ⟨fun y z he => h.agree _ _ ?_,fun y X hX => ?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · rw [put_other _ _ _ (hl _ hi),put_other _ _ _ (hl _ hi)]
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hi
    rw [put_self,put_self]
    exact he _ hX
  simp only [put_update]
  exact h.tested _ _ (mem_union_right _ (mem_image_of_mem _ hX))

theorem Indexed.realized (h : Indexed (append L j T) f) (hl : Fresh L (j+1))
    (x : View F u r) : Realized T (fun y => f (put x (j+1) y)) := by
  obtain ⟨C,hC⟩ := h.bound
  refine (h.test hl x).realize (C := C * ∏ i ∈ L, ‖x i‖) fun y => ?_
  refine (hC _).trans_eq ?_
  rw [put_prod _ _ hl,mul_assoc]

theorem Indexed.pair (h : Indexed (append (append L j V) (j+1) T) f)
    (hl : Fresh L (j+1)) (hk : Fresh L (j+2)) (x : View F u r) :
    Pair V T (fun y z => f (put (put x (j+1) y) (j+2) z)) := by
  refine ⟨fun z => ?_,fun y => h.realized (hk.append (by omega)) _⟩
  have he : append (append L j V) (j+1) T = append (append L (j+1) T) j V := by
    simp only [append]
    rw [union_assoc,union_assoc,union_comm (V.image _)]
  rw [he] at h
  simp only [put_swap x _ z (show j+1 ≠ j+2 by omega)]
  exact h.test (hl.append (by omega)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen
end
