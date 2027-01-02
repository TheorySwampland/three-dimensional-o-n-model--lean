module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Contract
import Mathlib.Tactic.Ring

/-! Passing a wall to the exterior context transposes its two
templates, but retains the exact original gate at each pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut WordJet PowerSeries TrivSqZeroExt
open scoped Classical

variable {α β κ : Type} [Fintype κ] (u v : Slot α β → Direction)

def turn (W : Wall α β κ) : Wall α β κ where
  inside := W.outside
  outside := W.inside
  key i j := W.key j i

def Plain (W : Wall α β κ) : Prop :=
  (∀ i, (W.inside i).plain) ∧ (∀ j, (W.outside j).plain)

theorem finish_comm (A P : Program α β) : (A.mul P).finish C u = (P.mul A).finish C u := by
  rw [← state_finish u u,← state_finish u u,state_mul,state_mul,mul_comm]

theorem closed_turn (W : Wall α β κ) (A P : Program α β) :
    closed u v P ((turn W).erase A) = closed u v P A -
      ∑ q : κ × κ, (A.mul (W.inside q.1)).finish C u * u (.inr (W.key q.1 q.2)) *
        closed u v P (W.outside q.2) := by
  rw [closed,closed,mul_comm,read_erase,mul_comm (snd (state u v P)),
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine congrArg (_ - ·) ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [closed,mul_comm (snd (state u v P)),finish_comm u _ A]
  change _ * u (.inr (W.key i j)) * (A.mul (W.inside i)).finish C u = _
  ac_rfl

def edge (W : Wall α β κ) (A P : Program α β) : Direction :=
  ∑ q : κ × κ,
    let L := A.mul (W.inside q.1)
    let R := (W.outside q.2).mul P
    let k := Sum.inr (W.key q.1 q.2)
    (-(L.finish C u * u k * root u v R) +
     -(L.finish C u * R.finish C u * v k))

theorem cross {W : Wall α β κ} (h : Plain W) (A P : Program α β) :
    closed u v (W.erase P) A = closed u v P ((turn W).erase A) + edge u v W A P := by
  rw [closed_erase u v W A P h.1,closed_turn,edge,sub_eq_add_neg,sub_eq_add_neg,
    add_assoc,← sum_neg_distrib,← sum_neg_distrib,← sum_add_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun q _ => ?_)
  dsimp only
  rw [split,closed_plain _ _ (h.2 q.2),zero_add]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
