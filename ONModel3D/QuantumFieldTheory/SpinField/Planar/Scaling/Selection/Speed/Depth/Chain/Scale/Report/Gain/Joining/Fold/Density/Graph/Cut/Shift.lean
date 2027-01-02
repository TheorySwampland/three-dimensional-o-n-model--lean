module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Turn
import Mathlib.Tactic.Ring

/-! Move the root through a chosen wall. Each capped side keeps the
same reference factors and the same local inverse on either reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut WordJet PowerSeries TrivSqZeroExt
open scoped Classical

variable {α β κ : Type} [Fintype κ] (u v : Slot α β → Direction)

theorem root_comm (A P : Program α β) :
    root u v (A.mul P) = root u v (P.mul A) := by
  rw [root,root,state_mul,state_mul,mul_comm]

theorem root_erase (W : Wall α β κ) (A P : Program α β) :
    root u v (A.mul (W.erase P)) = root u v (A.mul P) -
      ∑ q : κ × κ, root u v (A.mul (W.inside q.1)) * u (.inr (W.key q.1 q.2)) *
        ((W.outside q.2).mul P).finish C u := by
  rw [root,state_mul,fst_mul,read_erase]
  simp only [root,state_mul,fst_mul]

theorem shift_root (W : Wall α β κ) (A P : Program α β) :
    root u v (A.mul (W.erase P)) + edge u v W A P =
      root u v (P.mul ((turn W).erase A)) + edge u v (turn W) P A := by
  rw [root_erase,root_erase,root_comm u v P A,edge,edge,sub_eq_add_neg,sub_eq_add_neg,
    add_assoc,add_assoc (root u v (A.mul P)),← sum_neg_distrib,← sum_neg_distrib,
    ← sum_add_distrib,← sum_add_distrib]
  refine congrArg (_ + ·) ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  dsimp only [turn]
  rw [root_comm u v P (W.outside j),root_comm u v (W.inside i) A,
    finish_comm u P (W.outside j),finish_comm u (W.inside i) A]
  ring

def side (W : Wall α β κ) (A P : Program α β) (inside : Bool) : Direction :=
  if inside then edge u v (turn W) P A else edge u v W A P

def change (W : Wall α β κ) (A P : Program α β) (inside : Bool) : Direction :=
  if inside then root u v (P.mul ((turn W).erase A)) - root u v (A.mul (W.erase P)) else 0

theorem oriented (W : Wall α β κ) (A P : Program α β) (inside : Bool) :
    edge u v W A P = change u v W A P inside + side u v W A P inside := by
  cases inside with
  | false => simp [side,change]
  | true =>
    change _ = (_ - _) + edge u v (turn W) P A
    rw [sub_add_eq_add_sub,← shift_root,add_sub_cancel_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
