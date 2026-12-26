module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Block.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Binomial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Fold
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Passage.Exchange

/-! Condition on the allocation at the tip. The remaining two labels
at the origin give exactly the left channel, with the multiplicity two
of the mixed allocation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection

open Cloud (Stage spot)
open Collision.Ring (Stack)
open Collision.Evolution (draw combine)
open Replica.Free (Legs)

variable (ν : State) (z : UnitFn) (S : Stack)

private theorem left_draw (a : Stage) (P N : Legs) (l m : ℕ) :
    fold (spot 0 a) 2 (fun u => draw (spot Pole.tip a) l m
      (fun v => S.read ν z a.2 (u ++ v ++ P) N)) =
      combine false 0 left (fun i j => Coupled.raw ν z S a P N i j l m) / 4 := by
  apply fold_two
  intro u u' hu
  refine congrArg (draw (spot Pole.tip a) l m) (funext fun v => ?_)
  exact Ring.scaled_perm ν z a.2 (S.field z a.2) Finset.univ
    ((hu.append_right v).append_right P) (List.Perm.refl N)

theorem block_eq (k : ℕ) (a : Stage) (P N : Legs) :
    block ν z S k a P N = (∑ l ∈ Finset.range (2*k+2+1), ((2*k+2).choose l : ℝ) *
      combine false 0 left (fun i j => Coupled.raw ν z S a P N i j l (2*k+2-l))) /
        2^(2+(2*k+2)) := by
  have he (u : Legs) := fold_draw (spot Pole.tip a) (2*k+2)
    (F := fun v => S.read ν z a.2 (u ++ v ++ P) N)
    (fun {_ _} hv => Ring.scaled_perm ν z a.2 (S.field z a.2) Finset.univ
      ((hv.append_left u).append_right P) (List.Perm.refl N))
  unfold block
  simp only [he, fold_div, fold_sum, fold_const_mul, left_draw]
  rw [pow_add (2:ℝ) 2 (2*k+2)]
  simp only [← mul_div_assoc, ← Finset.sum_div, div_div, show (2:ℝ)^2 = 4 by norm_num]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection
