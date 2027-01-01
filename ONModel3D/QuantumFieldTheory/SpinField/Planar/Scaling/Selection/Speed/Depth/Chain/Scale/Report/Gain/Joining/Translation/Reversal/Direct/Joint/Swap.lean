module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Point

/-! Separate tests reduce a simultaneous change at all occupied positions to one change with point inputs elsewhere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint

open Finset Filter Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Register (Packet Isolated anchor)
open Shield.Final.Frozen (Row points)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update_self update_of_ne)
open Slot (Mass)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {a m n : ℕ}
    {X Y : Finset Site} {D S T : Finset (Finset Site)} {i : Site}
    (η : Wide) {f : Row F u r → ℝ}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000


theorem pin (hf : Shield.Final.Frozen.Test D f) (X : Finset Site) (μ : Space F u r X) :
    Shield.Final.Frozen.Test (D.erase X) (fun x => f (Function.update x X μ)) := by
  refine ⟨fun x y he => hf.agree _ _ (fun Y hY => ?_),fun x Y hY => ?_⟩
  · by_cases h : Y = X
    · subst Y
      rw [update_self,update_self]
    rw [update_of_ne h,update_of_ne h,he Y (mem_erase.mpr ⟨h,hY⟩)]
  simp only [Function.update_comm (mem_erase.mp hY).1]
  exact hf.tested _ _ (mem_erase.mp hY).2

theorem swap (hf : Shield.Final.Frozen.Test D f) (x y : Row F u r)
    (he : ∀ X ∈ D, ∀ w, f (Function.update (points η w) X (x X)) =
      f (Function.update (points η w) X (y X))) : f x = f y := by
  have hh (S : Finset (Finset Site)) (hS : S ⊆ D) (z : Row F u r)
      (hx : ∀ X ∈ S, z X = x X) (hy : ∀ X ∈ D, X ∉ S → z X = y X) : f z = f y := by
    induction S using Finset.induction_on generalizing z with
    | empty => exact hf.agree _ _ (fun X hX => hy X hX (notMem_empty _))
    | @insert X S hX ih =>
      have hu : f (Function.update z X (x X)) = f (Function.update z X (y X)) :=
        congrFun (Shield.Final.Frozen.Test.ext η (pin hf X _) (pin hf X _)
          (he X (hS (mem_insert_self _ _)))) z
      rw [← hx X (mem_insert_self _ _),Function.update_eq_self] at hu
      refine hu.trans (ih (fun _ h => hS (mem_insert_of_mem h)) _ (fun Y hY => ?_) ?_)
      · rw [update_of_ne (show Y ≠ X from fun h => hX (h ▸ hY)),hx Y (mem_insert_of_mem hY)]
      intro Y hY hn
      by_cases h : Y = X
      · subst Y
        rw [update_self]
      rw [update_of_ne h,hy Y hY (by simp [h,hn])]
  exact hh D Subset.rfl x (fun _ _ => rfl) (fun _ h hn => (hn h).elim)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint
end
