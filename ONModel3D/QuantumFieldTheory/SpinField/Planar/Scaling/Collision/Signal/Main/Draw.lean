module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Draw.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Passage.Exchange

/-! The remote word is permutation invariant for every stack.
Group its assignments by the two lengths, then pass the remote
sampling through both endpoint combinations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal

open Cloud (Stage spot)
open Collision.Ring (Stack)
open Collision.Evolution (draw combine)
open Collision.Coupled (product raw draw_combine)
open Replica.Free (Dose Legs)

private theorem draw_product (x : Dose) (l m k : ℕ) (v w : ℝ × ℝ)
    (F : Legs → ℕ → ℕ → ℕ → ℕ → ℝ) :
    draw x l m (fun L => product k v w (F L)) =
      product k v w (fun i j p q => draw x l m (fun L => F L i j p q)) := by
  unfold product
  rw [draw_combine x l m false 0 v (fun L i j => combine true k w (F L i j))]
  exact congrArg (combine false 0 v) (funext fun i => funext fun j =>
    draw_combine x l m true k w (fun L => F L i j))

private theorem pair_perm (ν : State) (z : UnitFn) (S : Stack) (k : ℕ) (v w : ℝ × ℝ)
    (a : Stage) (P N : Legs) {L L' : Legs} (hl : L.Perm L') :
    Coupled.pair ν z S k v w a P (N ++ L) = Coupled.pair ν z S k v w a P (N ++ L') := by
  refine congrArg (product k v w) (funext fun i => funext fun j => funext fun p =>
    funext fun q => ?_)
  refine congrArg (draw (spot 0 a) i j) (funext fun u =>
    congrArg (draw (spot Pole.tip a) p q) (funext fun t => ?_))
  exact Ring.scaled_perm ν z a.2 (S.field z a.2) Finset.univ (List.Perm.refl (u ++ t ++ P))
    (hl.append_left N)

theorem field_draw (ν : State) (z : UnitFn) (S : Stack) (k : ℕ) (R : ℝ)
    (v w : ℝ × ℝ) (a : Stage) (P N : Legs) :
    Projection.field ν z S k R v w a P N =
      (∑ l ∈ Finset.range (2*(k+2)+1), ((2*(k+2)).choose l : ℝ) *
        product k v w (fun i j p q => draw (spot (Pole.remote R) a) l (2*(k+2)-l)
          (fun L => raw ν z S a P (N ++ L) i j p q))) / 2^(2*(k+2)) := by
  unfold Projection.field
  rw [Projection.fold_draw _ _ (pair_perm ν z S k v w a P N)]
  refine congrArg (· / (2:ℝ)^(2*(k+2))) (Finset.sum_congr rfl fun l _ => ?_)
  rw [show (fun L => Coupled.pair ν z S k v w a P (N ++ L)) =
      (fun L => product k v w (raw ν z S a P (N ++ L))) from rfl,
    draw_product _ _ _ k v w (fun L => raw ν z S a P (N ++ L))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal
