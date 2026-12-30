module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Response
public import UniqueCFT.Lattice.Report.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Generate the positive background of a fine letter by
erasing its input at random. Each site is erased with the original
gain even if many rows of a coarse signal use that same site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Erase

open UniqueCFT.Report (Law)
open Recovery.Letter

variable {I A X : Type} [Fintype I] [DecidableEq I] [Fintype A] (e : Tag.Gain)

def coin : Law Bool where
  mass b := if b then e.val else 1-e.val
  positive b := by
    split
    · exact e.pos
    linarith only [e.lt]
  total := by simp

def coins (I : Type) [Fintype I] [DecidableEq I] : Law (I → Bool) :=
  Law.array fun _ => coin e

def take [Zero X] (b : Bool) (x : X) := if b then 0 else x

theorem mixture [Zero X] (f : X → Law A) (x : I → X) :
    Law.array (fun i => e.mix (f 0) (f (x i))) =
      (coins e I).bind (fun a => Law.array fun i => f (take (a i) (x i))) := by
  rw [coins,Law.array_bind (fun _ => coin e) (fun i a => f (take a (x i)))]
  refine congrArg Law.array (funext fun i => ?_)
  ext b
  simp only [Law.bind_mass,Law.mean,Fintype.sum_bool,coin,take,Tag.Gain.mix,
    ite_true,Bool.false_eq_true,ite_false,add_comm]

theorem erased (i : I) (m : ℝ) :
    (coins e I).mean (fun a => if a i then m else 0) = e.val*m := by
  let f (j : I) (b : Bool) := if j = i then (if b then m else 0) else 1
  have h (a : I → Bool) : (if a i then m else 0) = ∏ j, f j (a j) := by simp [f]
  simp_rw [h]
  rw [coins,Law.array_factor,Fintype.prod_eq_single i]
  · simp [Law.mean,f,coin]
  exact fun j hj => by simp [f,hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Erase
end
