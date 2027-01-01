module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free.Sites

/-! The free record is a finite padded word with an empty
occupied component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free

open Finset Network Network.Flow Acceleration
open Letter.Period.Magnetic.Packing (Grid)
open Precision.Raise (word word_idle word_else Record)
open scoped Classical

variable {m : ℕ} {A : Type} (H : ℝ) (z : Site) (S : Finset (Grid m)) (a : A)

def empty (A : Type) (H : ℝ) : Precision.Raise.Touched A (packet H) :=
  fun i => Fin.elim0 i

def records : (↥S → A) ≃ Record A (packet H) (grid z S) where
  toFun w := (empty A H,w ∘ index z S)
  invFun v := v.2 ∘ (index z S).symm
  left_inv w := funext fun i => congrArg w ((index z S).apply_symm_apply i)
  right_inv v := Prod.ext (funext fun i => Fin.elim0 i)
    (funext fun k => congrArg v.2 ((index z S).symm_apply_apply k))

theorem read_word (w : ↥S → A) :
    word (packet H) a (records H z S w) z = Gap.Array.pad S a w := by
  funext i
  by_cases hi : i ∈ S
  · rw [word_idle _ _ _ z i ((mem z S i).mpr hi),Gap.Array.pad,dite_eq_left hi]
    change w (index z S ((grid z S).equivFin (e z S ⟨i,hi⟩))) = _
    rw [index,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rw [word_else _ _ _ z i (by simp [Register.support]) (mt (mem z S i).mp hi),
    Gap.Array.pad,dite_eq_right hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free
end
