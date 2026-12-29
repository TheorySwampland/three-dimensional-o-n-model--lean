module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Square
import Mathlib.Algebra.Star.BigOperators

/-! # Commuting the temporal and spatial reflections of a local experiment -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Matrix
open scoped ComplexOrder Matrix


variable {S : Type*} {h k l m n : ℕ}

abbrev period (m k : ℕ) [NeZero m] : ℕ+ :=
  ⟨m*(k+1),Nat.mul_pos (NeZero.pos m) (Nat.succ_pos k)⟩

/-- Tile the time axis by a cell and the conjugate of its time reflection. -/
def stack (a : ℕ) [NeZero a] (f : Box (Fin (h+1) → S) k l → ℂ)
    (x : Box (ZMod (2*a*(h+1)) → S) k l) : ℂ :=
  ∏ t : ZMod (2*a), if t.val % 2 = 0 then
      star (f (fun i j u => x i j (cell (2*a) (h+1) (t,u.rev))))
    else f (fun i j u => x i j (cell (2*a) (h+1) (t,u)))

def stackAll (a : ℕ) [NeZero a] (F : Mark (Fin (h+1) → S) k l m n) :
    Mark (ZMod (2*a*(h+1)) → S) k l m n :=
  fun i j => stack a (F i j)

variable (a : ℕ) [NeZero a]

@[simp] theorem stack_one :
    stack a (1 : Box (Fin (h+1) → S) k l → ℂ) = 1 := by
  funext x
  simp [stack]

theorem stack_origin (m n : ℕ) (f : Box (Fin (h+1) → S) k l → ℂ) :
    stackAll a (origin m n f) = origin m n (stack a f) := by
  funext i j
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [stackAll,origin,single,Chain.single,hi,hj]

theorem stack_square (f : Box (Fin (h+1) → S) k l → ℂ) :
    stackAll a (square f) = square (stack a f) := by
  funext i j x
  by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;>
    simp [stackAll,square,tile,bar,rotate,hi,hj,stack,star_prod,apply_ite]

variable [NeZero m] [NeZero n]

/-- The same spatial marking evaluated on a sequence of complete layers. -/
def inspect (F : Mark (Fin (h+1) → S) k l m n)
    (y : Fin (h+1) → (ZMod (m*(k+1)) × ZMod (n*(l+1))) → S) :=
  read F (fun i j u => y u (i,j))

theorem read_stack (F : Mark (Fin (h+1) → S) k l m n)
    (x : ZMod (2*a*(h+1)) → (ZMod (m*(k+1)) × ZMod (n*(l+1))) → S) :
    read (stackAll a F) (fun i j t => x t (i,j)) =
      ∏ t : ZMod (2*a), if t.val % 2 = 0 then
        star (inspect F ((cells (2*a) (h+1) x t) ∘ Fin.rev))
      else inspect F (cells (2*a) (h+1) x t) := by
  unfold read
  simp only [stackAll,stack]
  conv_lhs =>
    enter [2,i]
    rw [Finset.prod_comm]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases ht : t.val % 2 = 0
  · simp only [ht,ite_true,inspect,read,star_prod]
    rfl
  · simp only [ht,ite_false,inspect,read]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
