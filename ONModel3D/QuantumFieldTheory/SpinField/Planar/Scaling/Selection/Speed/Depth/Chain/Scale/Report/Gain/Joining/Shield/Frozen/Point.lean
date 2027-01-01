module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Row

/-! Independent point masses determine all frozen inputs, including measures with no atoms. -/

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

variable {f k : Row F u r → ℝ}

theorem point_ext (η : Wide) {a b : Space F u r X → ℝ} (ha : Tested a) (hb : Tested b)
    (he : ∀ w, a (Support.point η w) = b (Support.point η w)) : a = b := by
  refine ha.ext hb (fun w => ?_)
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  have hp := he w
  rw [hA,hB,Support.point,map_smul,_root_.smul_apply,_root_.smul_apply,
    smul_eq_mul,smul_eq_mul] at hp
  rw [hA,hB]
  exact mul_left_cancel₀ (Slot.price_pos F η.val w.val).ne' hp

theorem Test.ext (η : Wide) (hf : Test D f) (hk : Test D k)
    (he : ∀ w, f (points η w) = k (points η w)) : f = k := by
  have hh (S : Finset (Finset Site)) (hS : S ⊆ D) (x : Row F u r)
      (w : ∀ X, Fiber F u r X)
      (hw : ∀ X ∈ D, X ∉ S → x X = Support.point η (w X)) : f x = k x := by
    induction S using Finset.induction_on generalizing x w with
    | empty =>
      have hp : ∀ X ∈ D, x X = points η w X := fun X hX => hw X hX (notMem_empty _)
      exact (hf.agree _ _ hp).trans ((he w).trans (hk.agree _ _ hp).symm)
    | @insert X S hX ih =>
      have hD := hS (mem_insert_self X S)
      have ht : (fun M => f (update x X M)) = (fun M => k (update x X M)) := by
        refine point_ext η (hf.tested x X hD) (hk.tested x X hD) fun z =>
          ih (fun _ hy => hS (mem_insert_of_mem hy)) _ (update w X z) ?_
        intro Y hY hn
        by_cases hy : Y = X
        · subst Y
          rw [Function.update_self,Function.update_self]
        rw [Function.update_of_ne hy,Function.update_of_ne hy]
        exact hw Y hY (by simp only [mem_insert,hy,hn,or_self,not_false_eq_true])
      simpa only [Function.update_eq_self] using congrFun ht (x X)
  exact funext fun x => hh D Subset.rfl x (Support.unit F u r)
    (fun _ h hn => (hn h).elim)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen
end
