module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Fixed

/-! Frozen positions can be tested on actual words one at a time while the newly inserted rows stay fixed. -/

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

def atoms (η : Wide) (w : ∀ i : SlotIndex, Fiber F u r i.2) : View F u r :=
  fun i => Support.point η (w i)

theorem put_old (x : View F u r) (k : ℕ) (y : Row F u r) (i : SlotIndex)
    (M : Space F u r i.2) (h : i.1 ≠ k) :
    put (update x i M) k y = update (put x k y) i M := by
  funext p
  by_cases he : p = i
  · subst p
    rw [put_other _ _ _ h,Function.update_self,Function.update_self]
  rw [Function.update_of_ne he,put,put,Function.update_of_ne he]

variable {f g : View F u r → ℝ}

theorem Indexed.hold (h : Indexed (append L j T) f) (hl : Fresh L (j+1))
    (y : Row F u r) : Indexed L (fun x => f (put x (j+1) y)) := by
  refine ⟨fun x z he => h.agree _ _ ?_,fun x i hi => ?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · rw [put_other _ _ _ (hl _ hi),put_other _ _ _ (hl _ hi),he _ hi]
    obtain ⟨X,_,rfl⟩ := mem_image.mp hi
    rw [put_self,put_self]
  · simp only [put_old _ _ _ _ _ (hl i hi)]
    exact h.tested _ _ (mem_union_left _ hi)
  obtain ⟨C,hC⟩ := h.bound
  refine ⟨C * ∏ X ∈ T, ‖y X‖, fun x => (hC _).trans_eq ?_⟩
  rw [put_prod _ _ hl,mul_assoc,mul_comm (∏ i ∈ L, ‖x i‖)]

theorem Indexed.ext (η : Wide) (hf : Indexed L f) (hg : Indexed L g)
    (he : ∀ w, f (atoms η w) = g (atoms η w)) : f = g := by
  have hh (S : Finset SlotIndex) (hS : S ⊆ L) (x : View F u r)
      (w : ∀ i : SlotIndex, Fiber F u r i.2)
      (hw : ∀ i ∈ L, i ∉ S → x i = Support.point η (w i)) : f x = g x := by
    induction S using Finset.induction_on generalizing x w with
    | empty =>
      have hp : ∀ i ∈ L, x i = atoms η w i := fun i hi => hw i hi (notMem_empty _)
      exact (hf.agree _ _ hp).trans ((he w).trans (hg.agree _ _ hp).symm)
    | @insert i S hi ih =>
      have hL := hS (mem_insert_self i S)
      have ht : (fun M => f (update x i M)) = (fun M => g (update x i M)) := by
        refine point_ext η (hf.tested x i hL) (hg.tested x i hL) fun z =>
          ih (fun _ hy => hS (mem_insert_of_mem hy)) _ (update w i z) ?_
        intro j hj hn
        by_cases h : j = i
        · subst j
          rw [Function.update_self,Function.update_self]
        rw [Function.update_of_ne h,Function.update_of_ne h]
        exact hw j hj (by simp only [mem_insert,h,hn,or_self,not_false_eq_true])
      simpa only [Function.update_eq_self] using congrFun ht (x i)
  exact funext fun x => hh L Subset.rfl x (fun i => Support.unit F u r i.2)
    (fun _ h hn => (hn h).elim)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen
end
