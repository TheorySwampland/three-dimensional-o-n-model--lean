module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Data.List.OfFn

/-! # Ordered products around a finite cycle -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Cycle

variable {n : ℕ} {R : Type*} [Monoid R]

/-- Multiply one period, starting at zero, in the natural order of the sites. -/
def word (M : ZMod n → R) : R :=
  (List.ofFn fun j : Fin n => M j.val).prod

/-- Multiply the next `l` factors, starting at `a` and allowing wraparound. -/
def segment (M : ZMod n → R) (a : ZMod n) (l : ℕ) : R :=
  (List.ofFn fun j : Fin l => M (a+j.val)).prod

theorem word_eq_segment (M : ZMod n → R) : word M = segment M 0 n := by
  simp only [word, segment, zero_add]

theorem segment_add (M : ZMod n → R) (a : ZMod n) (l k : ℕ) :
    segment M a (l+k) = segment M a l * segment M (a+l) k := by
  simp only [segment, List.ofFn_add, List.prod_append, Fin.val_castLE, Fin.val_natAdd,
    Nat.cast_add, add_assoc]

theorem segment_eq_pow (M : ZMod n → R) (a : ZMod n) (l : ℕ) (B : R)
    (h : ∀ j : ℕ, j < l → M (a+j) = B) : segment M a l = B^l := by
  have hf : (fun j : Fin l => M (a+j.val)) = fun _ => B := funext fun j => h j.val j.isLt
  rw [segment, hf, List.ofFn_const, List.prod_replicate]

theorem segment_const (B : R) (a : ZMod n) (l : ℕ) : segment (fun _ => B) a l = B^l :=
  segment_eq_pow (fun _ => B) a l B fun _ _ => rfl

theorem word_const (B : R) : word (n := n) (fun _ => B) = B^n := by
  rw [word_eq_segment, segment_const]

variable {I : Type*} [Fintype I] [DecidableEq I] [NeZero n]

/-- Changing the starting site of the full ordered period preserves its trace. -/
theorem trace_segment (M : ZMod n → Matrix I I ℂ) (a : ZMod n) :
    Matrix.trace (segment M a n) = Matrix.trace (word M) := by
  let k := a.val
  have hk : k ≤ n := a.val_le
  have hlen : k+(n-k) = n := Nat.add_sub_of_le hk
  have ha : (k : ZMod n) = a := ZMod.natCast_zmod_val a
  have hwrap : a+((n-k : ℕ) : ZMod n) = 0 := by
    rw [← ha, ← Nat.cast_add, hlen, ZMod.natCast_self]
  calc
    _ = Matrix.trace (segment M a ((n-k)+k)) := by rw [add_comm (n-k) k, hlen]
    _ = Matrix.trace (segment M a (n-k) * segment M 0 k) := by rw [segment_add, hwrap]
    _ = Matrix.trace (segment M 0 k * segment M a (n-k)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (segment M 0 (k+(n-k))) := by rw [segment_add, zero_add, ha]
    _ = _ := by rw [hlen, word_eq_segment]

theorem trace_word_shift (M : ZMod n → Matrix I I ℂ) (a : ZMod n) :
    Matrix.trace (word (fun t => M (a+t))) = Matrix.trace (word M) :=
  trace_segment M a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Cycle
end
