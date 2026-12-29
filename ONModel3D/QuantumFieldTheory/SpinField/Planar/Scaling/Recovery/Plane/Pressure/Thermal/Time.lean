module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Matrix.Clock
import Mathlib.Tactic.Ring

/-! Local integer time coordinates for the ordinary and doubled clocks. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal

structure Time {T : Type} (t : T → T) (n : ℕ) where
  point : ℤ → T
  inj : ∀ {x y : ℤ}, -(n : ℤ) ≤ x → x ≤ n → -(n : ℤ) ≤ y → y ≤ n → point x = point y → x = y
  step : ∀ x : ℤ, -(n : ℤ) ≤ x → x+1 ≤ n → t (point x) = point (x+1)

namespace Time

theorem intCast_inj_on (L : ℕ+) {n : ℕ} (h : 2*n < L.val) {x y : ℤ}
    (hx : -(n : ℤ) ≤ x) (hx' : x ≤ n) (hy : -(n : ℤ) ≤ y) (hy' : y ≤ n)
    (he : (x : ZMod L.val) = (y : ZMod L.val)) : x = y := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y L.val).mp he
  have habs : (y-x).natAbs ≤ 2*n := by omega
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using habs.trans_lt h))).symm

def single (L : ℕ+) {n : ℕ} (h : 2*n < L.val) (z : ℕ) : Time (· + 1 : ZMod L.val → ZMod L.val) n where
  point x := (z : ZMod L.val) + (x : ZMod L.val)
  inj hx hx' hy hy' e := intCast_inj_on L h hx hx' hy hy' (add_left_cancel e)
  step x _ _ := by rw [Int.cast_add,Int.cast_one,add_assoc]

def doublePoint (L : ℕ+) (b c : Bool) (x : ℤ) : Bool × ZMod L.val :=
  (if 0 < x then b ^^ c else b,(-1 : ZMod L.val) + (x : ZMod L.val))

private theorem point_last (L : ℕ+) {n : ℕ} (h : 2*n < L.val) (b c : Bool) {x : ℤ}
    (hx : -(n : ℤ) ≤ x) (hx' : x ≤ n) : (doublePoint L b c x).2 + 1 = 0 ↔ x = 0 := by
  change (-1 : ZMod L.val) + (x : ZMod L.val) + 1 = 0 ↔ x = 0
  rw [show (-1 : ZMod L.val) + (x : ZMod L.val) + 1 = (x : ZMod L.val) by ring]
  constructor
  · intro he
    exact intCast_inj_on L h hx hx' (by omega) (by omega) (by simpa only [Int.cast_zero] using he)
  · intro he
    simp [he]

def double (L : ℕ+) {n : ℕ} (h : 2*n < L.val) (b c : Bool) : Time (Clock.next L c) n where
  point := doublePoint L b c
  inj hx hx' hy hy' he := intCast_inj_on L h hx hx' hy hy' (add_left_cancel (congrArg Prod.snd he))
  step x hx hx' := by
    have hl := point_last L h b c hx (by omega : x ≤ n)
    apply Prod.ext
    · change (if (doublePoint L b c x).2 + 1 = 0 then (doublePoint L b c x).1 ^^ c
        else (doublePoint L b c x).1) = (doublePoint L b c (x+1)).1
      rw [if_congr hl rfl rfl]
      by_cases hzero : x = 0
      · subst x
        simp [doublePoint]
      · rw [ite_eq_right hzero]
        change (if 0 < x then b ^^ c else b) = if 0 < x+1 then b ^^ c else b
        exact if_congr (by omega) rfl rfl
    · change (-1 : ZMod L.val) + (x : ZMod L.val) + 1 = -1 + ((x+1 : ℤ) : ZMod L.val)
      rw [Int.cast_add,Int.cast_one,add_assoc]

@[simp] theorem double_zero (L : ℕ+) {n : ℕ} (h : 2*n < L.val) (b c : Bool) :
    (double L h b c).point 0 = (b,-1) := by
  simp [double,doublePoint]

theorem double_last (L : ℕ+) {n : ℕ} (h : 2*n < L.val) (b c : Bool) {x : ℤ}
    (hx : -(n : ℤ) ≤ x) (hx' : x ≤ n) :
    ((double L h b c).point x).2 + 1 = 0 ↔ x = 0 := point_last L h b c hx hx'

end Time

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal
end
