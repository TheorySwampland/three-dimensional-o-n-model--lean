module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Finish
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Dual
import Mathlib.Tactic.Ring

/-! The product rule at one wall separates the two capped sides
and the change of its inverse entry. No common time is imposed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut WordJet PowerSeries TrivSqZeroExt
open scoped Classical

variable {α β κ : Type} [Fintype κ]

theorem variation_erase (u v : Slot α β → Direction) (W : Wall α β κ)
    (A P : Program α β) :
    variation (A.mul (W.erase P)) u v = variation (A.mul P) u v +
      ∑ q : κ × κ,
        let L := A.mul (W.inside q.1)
        let R := (W.outside q.2).mul P
        let k := Sum.inr (W.key q.1 q.2)
        (-(L.finish C u * u k * variation R u v) +
         -(R.finish C u * u k * variation L u v) +
         -(L.finish C u * R.finish C u * v k)) := by
  have h := congrArg snd (finish_erase constants (liftSlot u v) W A P)
  simp only [snd_sub,snd_sum,DualNumber.snd_mul,fst_mul,first_finish,second_finish] at h
  rw [h,sub_eq_add_neg,← sum_neg_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun q _ => ?_)
  simp only [liftSlot,fst_mk,snd_mk]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
