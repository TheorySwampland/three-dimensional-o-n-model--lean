module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Translation
import Mathlib.Tactic

/-! For a fixed binomial index we may keep either diagonal difference
and expand the other one into point evaluations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open Diagonal (hop)
open Cyclic (coeff delta)

variable {N L : ℕ+}

def keep (rev : Bool) (k : ℕ) (j : Fin (k+1)) := if rev then k-j.val else j.val

def discard (rev : Bool) (k : ℕ) (j : Fin (k+1)) := keep (!rev) k j

def place (rev : Bool) (x : Cube L) (k : ℕ) (j : Fin (k+1)) (u : ℕ) :=
  hop (!rev) (hop false x (k-j.val)) u

theorem keep_le (rev : Bool) (k : ℕ) (j : Fin (k+1)) : keep rev k j ≤ k := by
  unfold keep
  split <;> omega

theorem keep_add (k : ℕ) (j : Fin (k+1)) : keep false k j + keep true k j = k := by
  simp only [keep,Bool.false_eq_true,ite_false,ite_true]
  omega

theorem part_eq (i : Fin N) (k : ℕ) (j : Fin (k+1)) (x : Cube L)
    (σ : Cube L → Spin N) (rev : Bool) :
    part i k j x σ =
      ((sweep L (!rev) - 1)^discard rev k j)
        (((sweep L rev - 1)^keep rev k j) (component i σ)) (hop false x (k-j.val)) := by
  have he : Commute (sweep L false - 1) (sweep L true - 1) :=
    ((sweep_comm L).sub_right (Commute.one_right _)).sub_left (Commute.one_left _)
  rw [part,mul_apply_eq_comp,sweep_pow]
  cases rev
  · rw [(he.pow_pow _ _).eq,mul_apply_eq_comp]
    rfl
  rfl

theorem part_sum (i : Fin N) (k : ℕ) (j : Fin (k+1)) (x : Cube L)
    (σ : Cube L → Spin N) (rev : Bool) :
    part i k j x σ =
      ∑ u : Fin (discard rev k j + 1), coeff (discard rev k j) u *
        delta rev (place rev x k j u.val) (keep rev k j) i σ := by
  rw [part_eq i k j x σ rev,alternating]
  simp only [sweep_pow,diagonal_difference,place]

theorem continuous_part (i : Fin N) (k : ℕ) (j : Fin (k+1)) (x : Cube L) :
    Continuous (part i k j x) := by
  simp_rw [show part i k j x = _ from funext (fun σ => part_sum i k j x σ false)]
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul (Cyclic.continuous_delta _ _ _ _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
