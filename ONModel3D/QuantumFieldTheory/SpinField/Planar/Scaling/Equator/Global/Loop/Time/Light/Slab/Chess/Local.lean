module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Limit

/-! # Local operator bounds from the eight-copy trace at the smallest period -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Matrix
open scoped ComplexOrder Matrix


open scoped Matrix.Norms.L2Operator

variable {n h k l : ℕ}

def small (f : Box (Fin (h+1) → Angular.Bits n) k l → ℂ) :=
  (operator (square f))ᴴ * operator (square f)

theorem small_trace (f : Box (Fin (h+1) → Angular.Bits n) k l → ℂ) :
    (small f).trace =
      (spatial n (period 2 h)).total (square (stack 1 f)) := by
  have e := trace_stacked 1 (square f)
  rw [pow_one,stack_square] at e
  exact e

theorem high_moment (j a : ℕ) [NeZero a]
    (f : Box (Fin (h+1) → Angular.Bits n) k l → ℂ) :
    let r := 2^j
    let s := 2*r
    let X := operator (origin s s f)
    let A := Flat.layer n (period s k) (period s l)
    ‖((Xᴴ*X)^a).trace‖^(s*s) ≤ ‖(small f^a).trace‖^(r*r) *
      ‖(A^(2*(h+1)*a)).trace‖^(s*s-1) := by
  dsimp only [small]
  rw [trace_stacked,trace_stacked,trace_blank,stack_origin,stack_square]
  exact (spatial n (period (2*a) h)).mark_bound j (stack a f)

/-- A local test on an arbitrarily large period only uses the blank
transfer norm there and the eight-copy trace on the smallest square. -/
theorem local_bound (j : ℕ) (f : Box (Fin (h+1) → Angular.Bits n) k l → ℂ) :
    let r := 2^j
    let s := 2*r
    let X := operator (origin s s f)
    let A := Flat.layer n (period s k) (period s l)
    ‖X‖^(2*(s*s)) ≤ ‖(small f).trace‖^(r*r) * ‖A‖^(2*(h+1)*(s*s-1)) := by
  let r := 2^j
  let s := 2*r
  refine trace_limit (operator (origin s s f)) (small f)
    (Flat.layer n (period s k) (period s l))
    (posSemidef_conjTranspose_mul_self _) (Flat.layer_pos _ _ _) (h+1) r ?_
  dsimp only
  intro a ha
  let _ : NeZero a := ⟨ha.ne'⟩
  exact high_moment j a f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
