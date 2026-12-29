module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Ring.Basic

/-! Successor on the doubled ring moves forward within an oriented band,
across each of the four seams, and through the periodic wrap. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space

def oriented {w : ℕ+} (s : Bool) (i : Fin w.val) : Fin w.val :=
  if s then i.rev else i

def dSite (d a : ℕ+) (s : Bool) (i : Fin d.val) : ZMod (2 * d + 2 * a).val :=
  ringWidth d a (dBand d a s (oriented s i))

def aSite (d a : ℕ+) (s : Bool) (i : Fin a.val) : ZMod (2 * d + 2 * a).val :=
  ringWidth d a (aBand d a s (oriented s i))

private theorem finEquiv_cast (n : ℕ) [NeZero n] (i : Fin n) :
    ZMod.finEquiv n i = (i.val : ZMod n) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact (ZMod.natCast_zmod_val ((ZMod.finEquiv (n + 1)) i)).symm

private theorem dSite_cast (d a : ℕ+) (s : Bool) (i : Fin d.val) :
    dSite d a s i = (((if s then d.val + a.val else 0) + i.val : ℕ) : ZMod (2 * d + 2 * a).val) := by
  let H : (d.val + a.val) + (d.val + a.val) = (2 * d + 2 * a).val := by
    change _ = 2 * d.val + 2 * a.val
    omega
  cases s with
  | false =>
    change ZMod.finEquiv _ (Fin.cast H (Fin.castAdd (d.val + a.val) (Fin.castAdd a.val i))) = _
    rw [finEquiv_cast]
    simp only [Bool.false_eq_true, ite_false, zero_add, Fin.val_cast, Fin.val_castAdd]
  | true =>
    change ZMod.finEquiv _ (Fin.cast H (Fin.natAdd (d.val + a.val) (Fin.castAdd a.val i.rev.rev))) = _
    rw [Fin.rev_rev, finEquiv_cast]
    rfl

private theorem aSite_cast (d a : ℕ+) (s : Bool) (i : Fin a.val) :
    aSite d a s i =
      (((if s then d.val + a.val + d.val else d.val) + i.val : ℕ) : ZMod (2 * d + 2 * a).val) := by
  let H : (d.val + a.val) + (d.val + a.val) = (2 * d + 2 * a).val := by
    change _ = 2 * d.val + 2 * a.val
    omega
  cases s with
  | false =>
    change ZMod.finEquiv _ (Fin.cast H (Fin.castAdd (d.val + a.val) (Fin.natAdd d.val i))) = _
    rw [finEquiv_cast]
    rfl
  | true =>
    change ZMod.finEquiv _ (Fin.cast H (Fin.natAdd (d.val + a.val) (Fin.natAdd d.val i.rev.rev))) = _
    rw [Fin.rev_rev, finEquiv_cast]
    exact congrArg (fun k : ℕ => (k : ZMod (2 * d + 2 * a).val))
      (Nat.add_assoc (d.val + a.val) d.val i.val).symm

private theorem cast_succ (m k : ℕ) : (k : ZMod m) + 1 = ((k + 1 : ℕ) : ZMod m) :=
  (Nat.cast_add_one k).symm

theorem dSite_next (d a : ℕ+) (s : Bool) (i : Fin (d.val - 1)) :
    dSite d a s (lowerSite d i) + 1 = dSite d a s (upperSite d i) := by
  rw [dSite_cast, dSite_cast, cast_succ]
  rfl

theorem aSite_next (d a : ℕ+) (s : Bool) (i : Fin (a.val - 1)) :
    aSite d a s (lowerSite a i) + 1 = aSite d a s (upperSite a i) := by
  rw [aSite_cast, aSite_cast, cast_succ]
  rfl

theorem dSite_seam (d a : ℕ+) (s : Bool) :
    dSite d a s (lastSite d) + 1 = aSite d a s 0 := by
  rw [dSite_cast, aSite_cast, cast_succ]
  apply congrArg (fun k : ℕ => (k : ZMod (2 * d + 2 * a).val))
  have hd := d.pos
  cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true, Fin.val_zero, lastSite] <;> omega

theorem aSite_seam (d a : ℕ+) (s : Bool) :
    aSite d a s (lastSite a) + 1 = dSite d a (!s) 0 := by
  rw [aSite_cast, dSite_cast, cast_succ]
  have ha := a.pos
  cases s
  · apply congrArg (fun k : ℕ => (k : ZMod (2 * d + 2 * a).val))
    simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true, Fin.val_zero, lastSite]
    omega
  · have hh : d.val + a.val + d.val + (lastSite a).val + 1 = (2 * d + 2 * a).val := by
      change d.val + a.val + d.val + (a.val - 1) + 1 = 2 * d.val + 2 * a.val
      omega
    simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, Fin.val_zero, add_zero,
      hh, ZMod.natCast_self, Nat.cast_zero]

theorem oriented_first (w : ℕ+) (s : Bool) : oriented s (0 : Fin w.val) = endpoint w s := rfl

theorem oriented_last (w : ℕ+) (s : Bool) : oriented s (lastSite w) = endpoint w (!s) := by
  have he : lastSite w = (0 : Fin w.val).rev := by apply Fin.ext; rfl
  rw [he]
  cases s <;> simp [oriented, endpoint]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space
end
