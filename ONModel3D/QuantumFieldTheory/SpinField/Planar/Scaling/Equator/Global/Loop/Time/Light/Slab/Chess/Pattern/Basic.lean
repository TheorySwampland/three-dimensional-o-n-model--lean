module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Cell
import Mathlib.Data.List.OfFn

/-! # A single marked cell and alternating reflected tiles -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess.Chain

open Matrix

variable {I J : Type*}

/-- A mark at the first cell, with identity elsewhere. -/
def single (n : ℕ) (f : I → ℂ) (t : ZMod n) : I → ℂ :=
  if t = 0 then f else 1

variable (D : Chain I J)

/-- Alternate reflected and original marks along the entire cycle. -/
def tile (r : ℕ) [NeZero r] (f : I → ℂ) (t : ZMod (2*r)) : I → ℂ :=
  if t.val % 2 = 0 then D.mirror f else f

theorem tile_pair_zero (r : ℕ) [NeZero r] (f : I → ℂ) (a : ZMod r) :
    D.tile r f (pair r (a,0)) = D.mirror f := by
  have h : (pair r (a,0)).val % 2 = 0 := by
    rw [pair_val, Fin.val_zero]
    omega
  rw [tile, ite_eq_left h]

theorem tile_pair_one (r : ℕ) [NeZero r] (f : I → ℂ) (a : ZMod r) :
    D.tile r f (pair r (a,1)) = f := by
  have h : (pair r (a,1)).val % 2 ≠ 0 := by
    rw [pair_val, show (1 : Fin 2).val = 1 by decide]
    omega
  rw [tile, ite_eq_right h]

variable [Fintype I] [Fintype J] [DecidableEq J]

theorem partition_single (n : ℕ) [NeZero n] (f : I → ℂ) :
    D.partition (single n f) = (D.matrix f * D.matrix 1 ^ (n-1)).trace := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [← D.trace, Cycle.word, List.ofFn_succ, List.prod_cons]
  have htail : (fun i : Fin k => D.matrix (single k.succ f (i.succ.val : ZMod k.succ))) =
      fun _ => D.matrix 1 := by
    funext i
    have hi : (i.succ.val : ZMod k.succ) ≠ 0 := by
      intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt i.succ.isLt, ZMod.val_zero] at hv
      exact Nat.succ_ne_zero i.val hv
    rw [single, ite_eq_right hi]
  rw [htail, List.ofFn_const, List.prod_replicate]
  simp only [Fin.val_zero, Nat.cast_zero, single, ite_true, Nat.succ_sub_one]

theorem partition_tile (r : ℕ) [NeZero r] (f : I → ℂ) :
    D.partition (D.tile r f) = (((D.matrix f)ᴴ * D.matrix f)^r).trace := by
  have hpair (a : Fin r) (i : Fin 2) :
      ((2*a.val+i.val : ℕ) : ZMod (2*r)) = pair r ((a.val : ZMod r),i) := by
    rw [pair_cast, ZMod.val_natCast_of_lt a.isLt]
  have hblock (a : Fin r) :
      (List.ofFn fun i : Fin 2 => D.matrix (D.tile r f ((2*a.val+i.val : ℕ) : ZMod (2*r)))).prod =
        (D.matrix f)ᴴ * D.matrix f := by
    simp_rw [hpair a]
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp only [List.prod_cons, List.prod_nil, mul_one, tile_pair_zero]
    have h : Fin.succ (0 : Fin 1) = (1 : Fin 2) := rfl
    rw [h, tile_pair_one, matrix_mirror]
  rw [← D.trace, Cycle.word, List.ofFn_mul', List.prod_flatten, List.map_ofFn]
  congr 1
  change (List.ofFn fun a : Fin r =>
    (List.ofFn fun i : Fin 2 => D.matrix (D.tile r f ((2*a.val+i.val : ℕ) : ZMod (2*r)))).prod).prod = _
  simp only [hblock, List.ofFn_const, List.prod_replicate]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess.Chain
end
