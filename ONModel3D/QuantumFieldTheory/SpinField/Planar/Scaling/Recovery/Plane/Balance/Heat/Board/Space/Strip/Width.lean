module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Strip.Basic

/-! Spatial successor follows the first copy and the reversed second
copy, joining them at their two endpoints. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space

def lowerSite (w : ℕ+) (i : Fin (w.val - 1)) : Fin w.val :=
  ⟨i, i.isLt.trans_le (Nat.sub_le _ _)⟩

def upperSite (w : ℕ+) (i : Fin (w.val - 1)) : Fin w.val :=
  ⟨i.val + 1, by have hi := i.isLt; omega⟩

def lastSite (w : ℕ+) : Fin w.val :=
  ⟨w.val - 1, by have hw := w.pos; omega⟩

private theorem finEquiv_cast (n : ℕ) [NeZero n] (i : Fin n) :
    ZMod.finEquiv n i = (i.val : ZMod n) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact (ZMod.natCast_zmod_val ((ZMod.finEquiv (n + 1)) i)).symm

private theorem width_left_cast (w : ℕ+) (i : Fin w.val) :
    widthIndex w (Sum.inl i) = (i.val : ZMod (2 * w).val) := by
  change ZMod.finEquiv _ (Fin.cast (two_mul w.val).symm (Fin.castAdd w.val i)) = _
  rw [finEquiv_cast]
  rfl

private theorem width_right_cast (w : ℕ+) (i : Fin w.val) :
    widthIndex w (Sum.inr i) = ((w.val + i.rev.val : ℕ) : ZMod (2 * w).val) := by
  change ZMod.finEquiv _ (Fin.cast (two_mul w.val).symm (Fin.natAdd w.val i.rev)) = _
  rw [finEquiv_cast]
  rfl

private theorem cast_succ (m k : ℕ) : (k : ZMod m) + 1 = ((k + 1 : ℕ) : ZMod m) :=
  (Nat.cast_add_one k).symm

theorem width_left_next (w : ℕ+) (i : Fin (w.val - 1)) :
    widthIndex w (Sum.inl (lowerSite w i)) + 1 = widthIndex w (Sum.inl (upperSite w i)) := by
  rw [width_left_cast, width_left_cast, cast_succ]
  rfl

theorem width_right_next (w : ℕ+) (i : Fin (w.val - 1)) :
    widthIndex w (Sum.inr (upperSite w i)) + 1 = widthIndex w (Sum.inr (lowerSite w i)) := by
  rw [width_right_cast, width_right_cast, cast_succ]
  apply congrArg (fun k : ℕ => (k : ZMod (2 * w).val))
  simp only [upperSite, lowerSite, Fin.val_rev]
  have hi := i.isLt
  omega

theorem width_last_next (w : ℕ+) :
    widthIndex w (Sum.inl (lastSite w)) + 1 = widthIndex w (Sum.inr (lastSite w)) := by
  rw [width_left_cast, width_right_cast, cast_succ]
  apply congrArg (fun k : ℕ => (k : ZMod (2 * w).val))
  simp only [lastSite, Fin.val_rev]
  have hw := w.pos
  omega

theorem width_first_next (w : ℕ+) :
    widthIndex w (Sum.inr 0) + 1 = widthIndex w (Sum.inl 0) := by
  have h : w.val + (0 : Fin w.val).rev.val + 1 = (2 * w).val := by
    change w.val + (0 : Fin w.val).rev.val + 1 = 2 * w.val
    simp only [Fin.val_rev, Fin.val_zero]
    have hw := w.pos
    omega
  rw [width_right_cast, width_left_cast, cast_succ, h, ZMod.natCast_self, Fin.val_zero, Nat.cast_zero]

theorem width_prod_last (w : ℕ+) (f : Fin w.val → ℝ) :
    (∏ i, f i) = (∏ i, f (lowerSite w i)) * f (lastSite w) := by
  obtain ⟨m, hm⟩ := w
  cases m with
  | zero => exact (Nat.not_lt_zero _ hm).elim
  | succ m => exact Fin.prod_univ_castSucc f

theorem width_prod_first (w : ℕ+) (f : Fin w.val → ℝ) :
    (∏ i, f i) = f 0 * ∏ i, f (upperSite w i) := by
  obtain ⟨m, hm⟩ := w
  cases m with
  | zero => exact (Nat.not_lt_zero _ hm).elim
  | succ m => exact Fin.prod_univ_succ f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space
end
