module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Stack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Signal
import Mathlib.Algebra.Star.BigOperators

/-! # Distinct displacement variables for all eight spacetime reflections -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Matrix
open scoped ComplexOrder Matrix


open Frequency

abbrev Slot := ZMod 2 × ZMod 2 × ZMod 2

/-- Enumerate the eight reflections, with the unchanged one first. -/
def slot : Fin 8 ≃ Slot :=
  let e : Fin 8 ≃ Slot :=
    (Fintype.equivFinOfCardEq (by simp [Slot,ZMod.card] : Fintype.card Slot = 8)).symm
  e.trans (Equiv.swap (e 0) (1,1,1))

theorem slot_zero : slot 0 = (1,1,1) := by simp [slot]

def reverse (r : ZMod 2) {k : ℕ} (i : Fin (k+1)) :=
  cell 2 (k+1) (r, if r.val % 2 = 0 then i.rev else i)

def mirror (r : ZMod 2) (z : ℂ) := if r.val % 2 = 0 then star z else z

variable {S : Type*} {h k l : ℕ}

abbrev Grid (S : Type*) (h k l : ℕ) :=
  Field (ZMod (2*(h+1)) → S) (2*(k+1)) (2*(l+1))

def pick (v : Slot) (x : Grid S h k l) : Box (Fin (h+1) → S) k l :=
  fun i j t => x (reverse v.1 i) (reverse v.2.1 j) (reverse v.2.2 t)

def value (v : Slot) (f : Box (Fin (h+1) → S) k l → ℂ) (x : Grid S h k l) : ℂ :=
  mirror v.1 (mirror v.2.1 (mirror v.2.2 (f (pick v x))))

theorem read_square (f : Box (Fin (h+1) → S) k l → ℂ) (x : Grid S h k l) :
    read (square (stack 1 f)) x = ∏ v : Slot, value v f x := by
  rw [read,Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun b _ => ?_
  by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0 <;>
    simp [square,tile,bar,rotate,stack,view,value,mirror,ha,hb,star_prod,apply_ite]
  all_goals
    refine Finset.prod_congr rfl fun t _ => ?_
    unfold pick
    by_cases ht : t.val % 2 = 0 <;> simp [reverse,ha,hb,ht]

theorem mirror_signed (a : ZMod 2) (odd : Bool) (m : ℕ) (f : ℤ → ℂ) :
    mirror a (signed odd m f) = signed odd m (fun j => mirror a (f j)) := by
  by_cases h : a.val % 2 = 0 <;> simp only [mirror,h,ite_true,ite_false,star_signed]

def signal (odd : Bool) (m : ℕ) (F : ℤ → Box (Fin (h+1) → S) k l → ℂ) :
    Box (Fin (h+1) → S) k l → ℂ := fun x => signed odd m (fun j => F j x)

theorem value_signal (v : Slot) (odd : Bool) (m : ℕ)
    (F : ℤ → Box (Fin (h+1) → S) k l → ℂ) (x : Grid S h k l) :
    value v (signal odd m F) x = signed odd m (fun j => value v (F j) x) := by
  simp only [value,signal,mirror_signed]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
