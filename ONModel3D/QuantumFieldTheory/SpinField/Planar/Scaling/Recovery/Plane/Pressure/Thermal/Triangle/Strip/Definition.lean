module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! The flat torus split into two half-circles, with the signed orientation
of the longitudinal bonds chosen by the side of the reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open Balance.Heat.Board
open Scaling.Equator.Loop.Time.Light.Slab

def stripSide (m L : ℕ+) (x : Flat.Section (2*m) L) : Bool :=
  decide (m.val ≤ x.1.val)

def stripStep (m L : ℕ+) (j : Fin 2) (x : Flat.Section (2*m) L) : Flat.Section (2*m) L :=
  if j = 0 then (x.1+1,x.2) else
    (x.1,if stripSide m L x then x.2-1 else x.2+1)

def stripMirror (m L : ℕ+) : Flat.Section (2*m) L ≃ Flat.Section (2*m) L where
  toFun x := (-1-x.1,x.2)
  invFun x := (-1-x.1,x.2)
  left_inv x := Prod.ext (by change -1-(-1-x.1) = _; abel) rfl
  right_inv x := Prod.ext (by change -1-(-1-x.1) = _; abel) rfl

theorem stripMirror_involutive (m L : ℕ+) : Function.Involutive (stripMirror m L) :=
  (stripMirror m L).left_inv

theorem strip_side_false (m L : ℕ+) (x : Flat.Section (2*m) L) :
    stripSide m L x = false ↔ x.1.val < m.val := by
  rw [stripSide, decide_eq_false_iff_not, not_le]

theorem strip_mirror_val (m : ℕ+) (x : ZMod (2*m:ℕ+).val) :
    (-1-x).val = (2*m:ℕ+).val-1-x.val := by
  let N := (2*m:ℕ+).val
  have hx : x.val < N := ZMod.val_lt x
  have ha : N-1-x.val = N-(1+x.val) := by omega
  have he : ((N-1-x.val : ℕ) : ZMod N) = -1-x := by
    rw [ha, Nat.cast_sub (by omega : 1+x.val ≤ N), ZMod.natCast_self,
      Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    abel
  rw [← he, ZMod.val_natCast_of_lt (by omega : N-1-x.val < N)]

private theorem decide_ne_iff (p q : Prop) [Decidable p] [Decidable q] :
    decide p ≠ decide q ↔ (p ∧ ¬ q) ∨ (q ∧ ¬ p) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]

theorem strip_flip (m L : ℕ+) (x : Flat.Section (2*m) L) :
    stripSide m L (stripMirror m L x) = !stripSide m L x := by
  have hx : x.1.val < 2*m.val := ZMod.val_lt x.1
  have hm := m.pos
  rw [Bool.eq_not_iff]
  change decide (m.val ≤ (-1-x.1).val) ≠ decide (m.val ≤ x.1.val)
  rw [strip_mirror_val, decide_ne_iff]
  change (m.val ≤ 2*m.val-1-x.1.val ∧ ¬ m.val ≤ x.1.val) ∨
    (m.val ≤ x.1.val ∧ ¬ m.val ≤ 2*m.val-1-x.1.val)
  omega

theorem strip_succ_val (m : ℕ+) (x : ZMod (2*m:ℕ+).val) :
    (x+1).val = if x.val+1 < (2*m:ℕ+).val then x.val+1 else 0 := by
  have hx := ZMod.val_lt x
  have he : x+1 = ((x.val+1 : ℕ) : ZMod (2*m:ℕ+).val) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [he]
  split_ifs with h
  · exact ZMod.val_natCast_of_lt h
  · rw [show x.val+1 = (2*m:ℕ+).val by omega, ZMod.natCast_self, ZMod.val_zero]

private theorem cut_arithmetic {m x : ℕ} (hm : 0 < m) (hx : x < 2*m) :
    ((m ≤ (if x+1 < 2*m then x+1 else 0)) ∧ ¬ m ≤ x) ∨
      (m ≤ x ∧ ¬ m ≤ (if x+1 < 2*m then x+1 else 0)) ↔ x = m-1 ∨ x = 2*m-1 := by
  split_ifs <;> omega

theorem strip_cut_iff (m L : ℕ+) (x : Flat.Section (2*m) L) :
    stripSide m L (stripStep m L 0 x) ≠ stripSide m L x ↔
      x.1.val = m.val-1 ∨ x.1.val = (2*m:ℕ+).val-1 := by
  change decide (m.val ≤ (x.1+1).val) ≠ decide (m.val ≤ x.1.val) ↔ _
  rw [strip_succ_val, decide_ne_iff]
  exact cut_arithmetic m.pos (ZMod.val_lt x.1)

theorem strip_reverse (m L : ℕ+) (j : Fin 2) (x : Flat.Section (2*m) L) :
    stripStep m L j (stripMirror m L (stripStep m L j x)) = stripMirror m L x := by
  fin_cases j
  · change (-1-(x.1+1)+1,x.2) = (-1-x.1,x.2)
    refine Prod.ext ?_ rfl
    abel
  · let y := stripStep m L 1 x
    have h : stripSide m L (stripMirror m L y) = !stripSide m L x := by
      rw [strip_flip]
      rfl
    change (-1-x.1,if stripSide m L (stripMirror m L y) then y.2-1 else y.2+1) =
      (-1-x.1,x.2)
    rw [h]
    cases hx : stripSide m L x <;> simp [y,stripStep,hx]

theorem strip_bridge (m L : ℕ+) (j : Fin 2) (x : Flat.Section (2*m) L)
    (h : stripSide m L (stripStep m L j x) ≠ stripSide m L x) :
    stripStep m L j x = stripMirror m L x := by
  fin_cases j
  · have hc := (strip_cut_iff m L x).mp h
    change (x.1+1,x.2) = (-1-x.1,x.2)
    refine Prod.ext ?_ rfl
    apply ZMod.val_injective _
    rw [strip_succ_val,strip_mirror_val]
    have hm := m.pos
    change x.1.val = m.val-1 ∨ x.1.val = 2*m.val-1 at hc
    change (if x.1.val+1 < 2*m.val then x.1.val+1 else 0) = 2*m.val-1-x.1.val
    rcases hc with hc|hc <;> split_ifs <;> omega
  · exact (h rfl).elim

def strip (m L : ℕ+) : Double (Flat.Section (2*m) L) where
  side := stripSide m L
  rev := stripMirror m L
  flip := strip_flip m L
  involutive := stripMirror_involutive m L
  step := stripStep m L
  reverse := strip_reverse m L
  bridge := strip_bridge m L

theorem strip_side (m L : ℕ+) (x : Flat.Section (2*m) L) :
    (strip m L).side x = false ↔ x.1.val < m.val :=
  strip_side_false m L x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
