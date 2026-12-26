module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Draw.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Passage.Exchange

/-! Either endpoint can be evaluated last. The two orders of the
sampled positive legs differ only by a permutation. The same identities
hold after averaging over the shared family of stacks. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled

open Cloud (Stage spot)
open Collision.Ring (Stack)
open Collision.Evolution (Ensemble draw combine channel read test_power)
open Replica.Free (Legs)

variable (ν : State) (z : UnitFn) (S : Stack) (k : ℕ) (v w : ℝ × ℝ) (a : Stage) (P N : Legs)

theorem raw_left (i j l m : ℕ) :
    raw ν z S a P N i j l m =
      draw (spot Pole.tip a) l m (fun u => read ν z S false a (u ++ P) N i j) := by
  rw [raw, draw_comm (spot 0 a) (spot Pole.tip a) i j l m
    (fun u t => S.read ν z a.2 (u ++ t ++ P) N)]
  simp only [Evolution.read, test_power, Vertical.center, Bool.false_eq_true, ↓reduceIte, List.append_assoc]

theorem raw_right (i j l m : ℕ) :
    raw ν z S a P N i j l m =
      draw (spot 0 a) i j (fun u => read ν z S true a (u ++ P) N l m) := by
  simp only [raw, Evolution.read, test_power, Vertical.center, ↓reduceIte]
  refine congrArg (draw (spot 0 a) i j) (funext fun u => ?_)
  refine congrArg (draw (spot Pole.tip a) l m) (funext fun t => ?_)
  rw [List.append_assoc]
  exact Ring.scaled_perm ν z a.2 (S.field z a.2) Finset.univ
    (List.perm_append_comm_assoc u t P) (List.Perm.refl N)

theorem pair_left :
    pair ν z S k v w a P N = combine true k w (fun l m =>
      draw (spot Pole.tip a) l m (fun u => channel ν z S false 0 v a (u ++ P) N)) := by
  rw [pair, product_swap]
  refine congrArg (combine true k w) (funext fun l => funext fun m => ?_)
  unfold channel
  rw [draw_combine (spot Pole.tip a) l m false 0 v (fun u => read ν z S false a (u ++ P) N)]
  exact congrArg (combine false 0 v) (funext fun i => funext fun j => raw_left ν z S a P N i j l m)

theorem pair_right :
    pair ν z S k v w a P N = combine false 0 v (fun i j =>
      draw (spot 0 a) i j (fun u => channel ν z S true k w a (u ++ P) N)) := by
  rw [pair, product]
  refine congrArg (combine false 0 v) (funext fun i => funext fun j => ?_)
  unfold channel
  rw [draw_combine (spot 0 a) i j true k w (fun u => read ν z S true a (u ++ P) N)]
  exact congrArg (combine true k w) (funext fun l => funext fun m => raw_right ν z S a P N i j l m)

theorem both_left (p : Bool) (D : Ensemble) (ν : State) (z : UnitFn) (k : ℕ) (v w : ℝ × ℝ)
    (a : Stage) (P N : Legs) :
    both p D ν z k v w a P N = combine true k w (fun l m =>
      draw (spot Pole.tip a) l m (fun u => value p D ν z false 0 v a (u ++ P) N)) := by
  simp only [both, pair_left, sum_combine, value, draw_sum]

theorem both_right (p : Bool) (D : Ensemble) (ν : State) (z : UnitFn) (k : ℕ) (v w : ℝ × ℝ)
    (a : Stage) (P N : Legs) :
    both p D ν z k v w a P N = combine false 0 v (fun i j =>
      draw (spot 0 a) i j (fun u => value p D ν z true k w a (u ++ P) N)) := by
  simp only [both, pair_right, sum_combine, value, draw_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled
