module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! # Consecutive cells on a finite periodic axis -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

private theorem finEquiv_val (n : ℕ) [NeZero n] (i : Fin n) :
    (ZMod.finEquiv n i).val = i.val := by
  cases n with
  | zero => exact i.elim0
  | succ n => rfl

/-- The coordinate of a site specified by its cell and position within the cell. -/
def cell (m k : ℕ) [NeZero m] [NeZero k] : (ZMod m × Fin k) ≃ ZMod (m*k) :=
  ((ZMod.finEquiv m).symm.toEquiv.prodCongr (Equiv.refl (Fin k))).trans
    (finProdFinEquiv.trans (ZMod.finEquiv (m*k)).toEquiv)

variable (m k : ℕ) [NeZero m] [NeZero k]

theorem cell_val (a : ZMod m) (i : Fin k) : (cell m k (a,i)).val = k*a.val+i.val := by
  have ha : ((ZMod.finEquiv m).symm a).val = a.val := by
    rw [← finEquiv_val m ((ZMod.finEquiv m).symm a), RingEquiv.apply_symm_apply]
  change (ZMod.finEquiv (m*k) (finProdFinEquiv ((ZMod.finEquiv m).symm a,i))).val = _
  rw [finEquiv_val]
  change i.val+k*((ZMod.finEquiv m).symm a).val = _
  rw [ha, Nat.add_comm]

theorem cell_cast (a : ZMod m) (i : Fin k) :
    cell m k (a,i) = ((k*a.val+i.val : ℕ) : ZMod (m*k)) := by
  rw [← ZMod.natCast_zmod_val (cell m k (a,i)), cell_val]

theorem cell_step (a : ZMod m) (i : Fin k) (hi : i.val+1 < k) :
    cell m k (a,i)+1 = cell m k (a,⟨i.val+1,hi⟩) := by
  rw [cell_cast, cell_cast, ← Nat.cast_one, ← Nat.cast_add, Nat.add_assoc]

theorem cell_wrap (a : ZMod m) (i : Fin k) (hi : i.val+1 = k) :
    cell m k (a,i)+1 = cell m k (a+1,0) := by
  have hnext : k*a.val+i.val+1 = k*(a.val+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have haval : (a+1).val = (a.val+1) % m := by
    have h : a+1 = ((a.val+1 : ℕ) : ZMod m) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [h, ZMod.val_natCast]
  simp only [cell_cast, Fin.val_zero, Nat.add_zero]
  rw [← Nat.cast_one, ← Nat.cast_add, hnext, haval]
  by_cases h : a.val+1 < m
  · rw [Nat.mod_eq_of_lt h]
  · have ha := ZMod.val_lt a
    have he : a.val+1 = m := by omega
    rw [he, Nat.mod_self, Nat.mul_zero, Nat.cast_zero, Nat.mul_comm k m, ZMod.natCast_self]

theorem cell_wrap_last (a : ZMod m) :
    cell m k (a,⟨k-1,Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne k)) Nat.zero_lt_one⟩)+1 =
      cell m k (a+1,0) := by
  refine cell_wrap m k a _ ?_
  exact Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne k))

variable (r : ℕ) [NeZero r]

/-- The coordinate of either member of a consecutive pair. -/
def pair : (ZMod r × Fin 2) ≃ ZMod (2*r) :=
  (cell r 2).trans (ZMod.ringEquivCongr (Nat.mul_comm r 2)).toEquiv

theorem pair_cast (a : ZMod r) (i : Fin 2) :
    pair r (a,i) = ((2*a.val+i.val : ℕ) : ZMod (2*r)) := by
  change ZMod.ringEquivCongr (Nat.mul_comm r 2) (cell r 2 (a,i)) = _
  rw [cell_cast, map_natCast]

theorem pair_val (a : ZMod r) (i : Fin 2) : (pair r (a,i)).val = 2*a.val+i.val := by
  have h := ZMod.val_lt (cell r 2 (a,i))
  rw [cell_val, Nat.mul_comm r 2] at h
  rw [pair_cast, ZMod.val_natCast_of_lt h]

theorem pair_step (a : ZMod r) : pair r (a,0)+1 = pair r (a,1) := by
  have h := congrArg (ZMod.ringEquivCongr (Nat.mul_comm r 2))
    (cell_step r 2 a 0 (by decide))
  rw [map_add, map_one] at h
  exact h

theorem pair_wrap (a : ZMod r) : pair r (a,1)+1 = pair r (a+1,0) := by
  have h := congrArg (ZMod.ringEquivCongr (Nat.mul_comm r 2)) (cell_wrap r 2 a 1 (by decide))
  rw [map_add, map_one] at h
  exact h

theorem prod_pair {R : Type*} [CommMonoid R] (f : ZMod (2*r) → R) :
    (∏ t, f t) = ∏ a : ZMod r, f (pair r (a,0)) * f (pair r (a,1)) := by
  rw [← (pair r).prod_comp f, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun a _ => Fin.prod_univ_two (fun i => f (pair r (a,i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
