module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Row

/-! Extend a finite tuple by zeros, keeping the dependent support at every slot. -/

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

variable (e : Fin D.card ≃ ↥D)

def pad (v : ∀ i, Space F u r (e i).val) : Row F u r :=
  fun X => if h : X ∈ D then
    (Equiv.piCongrLeft (fun Y : ↥D => Space F u r Y.val) e v) ⟨X,h⟩ else 0

theorem pad_apply (v : ∀ i, Space F u r (e i).val) (i : Fin D.card) :
    pad e v (e i).val = v i := by
  rw [pad,dite_eq_left (e i).property]
  exact Equiv.piCongrLeft_apply_apply (fun Y : ↥D => Space F u r Y.val) e v i

theorem pad_prod (v : ∀ i, Space F u r (e i).val) :
    (∏ X ∈ D, ‖pad e v X‖) = ∏ i, ‖v i‖ := by
  rw [← prod_attach D]
  change (∏ X : ↥D, ‖pad e v X.val‖) = _
  rw [← e.prod_comp (fun X => ‖pad e v X.val‖)]
  exact prod_congr rfl fun i _ => congrArg norm (pad_apply e v i)

variable {f : Row F u r → ℝ}

theorem Test.pad_agree (hf : Test D f) (x : Row F u r) :
    f x = f (pad e (fun i => x (e i).val)) := by
  refine hf.agree _ _ fun X hX => ?_
  obtain ⟨i,hi⟩ := e.surjective ⟨X,hX⟩
  have he : (e i).val = X := congrArg Subtype.val hi
  subst X
  exact (pad_apply e (fun i => x (e i).val) i).symm

theorem Test.pad_tested [DecidableEq (Fin D.card)] (hf : Test D f) (v : ∀ i, Space F u r (e i).val) (i : Fin D.card) :
    Tested (fun M => f (pad e (update v i M))) := by
  have he (M : Space F u r (e i).val) :
      f (pad e (update v i M)) = f (update (pad e v) (e i).val M) := by
    refine hf.agree _ _ fun X hX => ?_
    obtain ⟨j,hj⟩ := e.surjective ⟨X,hX⟩
    have hh : (e j).val = X := congrArg Subtype.val hj
    subst X
    rw [pad_apply]
    by_cases hi : j = i
    · subst j
      rw [Function.update_self,Function.update_self]
    have hn : (e j).val ≠ (e i).val := fun h => hi (e.injective (Subtype.ext h))
    rw [Function.update_of_ne hi,Function.update_of_ne hn,pad_apply]
  simp only [he]
  exact hf.tested _ _ (e i).property

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen
end
