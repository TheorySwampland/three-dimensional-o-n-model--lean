module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Walk.Total
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Read

/-! A transverse insertion in the first-color chain, in the finite
identity of xy-threshold/dormant/residence.md (4). The two signed legs
give opposite contributions when the active label tries to end there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation

abbrev Table (I : Type) := (I → ℕ) → (I → ℕ) → C(I → ℝ,ℝ)

variable {I : Type} [DecidableEq I]

def unit (x : I) : I → ℕ := Pi.single x 1

def active (a : I) (T : Table I) (p n : I → ℕ) :=
  T (p + unit a) n + T p (n + unit a)

def close (a : I) (T : Table I) (p n : I → ℕ) :=
  (p a : ℝ) • T (p - unit a) n + (n a : ℝ) • T p (n - unit a)

def diff (x : I) (T : Table I) : Table I := fun p n =>
  T (p + unit x) n - T p (n + unit x)

/-- The mark 1 - 2 sin² with the current radius on the sine factor. -/
def mark (x : I) (T : Table I) : Table I := T + (1/2:ℝ) • diff x (diff x T)

theorem active_diff (a x : I) (T : Table I) (p n : I → ℕ) :
    active a (diff x T) p n =
      active a T (p + unit x) n - active a T p (n + unit x) := by
  unfold active diff
  rw [add_right_comm p (unit a),add_right_comm n (unit a)]
  abel

private theorem remove_one (a x : I) (p : I → ℕ) (T : (I → ℕ) → C(I → ℝ,ℝ)) :
    ((p + unit x) a : ℝ) • T (p + unit x - unit a) =
      (p a : ℝ) • T (p - unit a + unit x) + if a = x then T p else 0 := by
  by_cases ha : a = x
  · subst x
    have hs : p + unit a - unit a = p := funext fun i => Nat.add_sub_cancel _ _
    rw [ite_eq_left rfl,hs,Pi.add_apply,unit,Pi.single_eq_same,Nat.cast_add,
      Nat.cast_one,add_smul,one_smul]
    by_cases hp : p a = 0
    · simp [hp]
    have hl : (Pi.single a 1 : I → ℕ) ≤ p := by
      intro i
      by_cases hi : i = a
      · subst i; rw [Pi.single_eq_same]; exact Nat.one_le_iff_ne_zero.mpr hp
      · rw [Pi.single_eq_of_ne hi]; exact Nat.zero_le _
    rw [show p - Pi.single a 1 + Pi.single a 1 = p from
      funext fun i => Nat.sub_add_cancel (hl i)]
  · have he : p + unit x - unit a = p - unit a + unit x := by
      funext i
      by_cases hi : i = a
      · subst i
        simp [unit,Pi.single_eq_of_ne ha]
      · simp [unit,Pi.single_eq_of_ne hi]
    rw [he,ite_eq_right ha,add_zero,Pi.add_apply,unit,Pi.single_eq_of_ne ha,add_zero]

theorem close_diff (a x : I) (T : Table I) (p n : I → ℕ) :
    close a (diff x T) p n =
      close a T (p + unit x) n - close a T p (n + unit x) := by
  have hp := remove_one a x p (fun r => T r n)
  have hn := remove_one a x n (T p)
  unfold close diff
  rw [hp,hn,smul_sub,smul_sub]
  abel

theorem active_mark (a x : I) (T : Table I) (p n : I → ℕ) :
    active a (mark x T) p n = active a T p n + (1/2:ℝ) • active a (diff x (diff x T)) p n := by
  simp only [active,mark,Pi.add_apply,Pi.smul_apply,smul_add]
  abel

theorem close_mark (a x : I) (T : Table I) (p n : I → ℕ) :
    close a (mark x T) p n = close a T p n + (1/2:ℝ) • close a (diff x (diff x T)) p n := by
  ext q
  simp only [close,mark,Pi.add_apply,Pi.smul_apply,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,smul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation
end
