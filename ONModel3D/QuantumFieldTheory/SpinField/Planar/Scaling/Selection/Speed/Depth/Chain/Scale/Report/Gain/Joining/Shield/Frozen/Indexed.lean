module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.Slots

/-! Store a real multilinear measurement at the exact positions fixed by the history. -/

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

abbrev View (F : Frame κ) (u r : ℝ) := ∀ i : SlotIndex, Space F u r i.2

structure Indexed (L : Finset SlotIndex) (f : View F u r → ℝ) : Prop where
  agree : ∀ x y, (∀ i ∈ L, x i = y i) → f x = f y
  tested : ∀ x i, i ∈ L → Tested (fun M => f (update x i M))
  bound : ∃ C, ∀ x, ‖f x‖ ≤ C * ∏ i ∈ L, ‖x i‖

theorem indexed (e : Fin L.card ≃ ↥L)
    (A : ContinuousMultilinearMap ℝ (fun i => Space F u r (e i).val.2) ℝ)
    (ha : ∀ v i, Tested (fun M => A (update v i M))) :
    Indexed L (fun x : View F u r => A (fun i => x (e i).val)) := by
  refine ⟨fun x y h => congrArg A (funext fun i => h _ (e i).property),?_,⟨‖A‖,?_⟩⟩
  · intro x i hi
    obtain ⟨k,hk⟩ := e.surjective ⟨i,hi⟩
    have he : (e k).val = i := congrArg Subtype.val hk
    subst i
    have hu (M : Space F u r (e k).val.2) :
        (fun j => update x (e k).val M (e j).val) =
          update (fun j => x (e j).val) k M := by
      funext j
      by_cases hj : j = k
      · subst j
        rw [Function.update_self,Function.update_self]
      have hn : (e j).val ≠ (e k).val := fun h => hj (e.injective (Subtype.ext h))
      rw [Function.update_of_ne hn,Function.update_of_ne hj]
    simp only [hu]
    exact ha _ _
  intro x
  refine (A.le_opNorm _).trans_eq (congrArg (‖A‖ * ·) ?_)
  rw [e.prod_comp (fun i => ‖x i.val‖)]
  exact prod_attach L (fun i => ‖x i‖)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen
end
