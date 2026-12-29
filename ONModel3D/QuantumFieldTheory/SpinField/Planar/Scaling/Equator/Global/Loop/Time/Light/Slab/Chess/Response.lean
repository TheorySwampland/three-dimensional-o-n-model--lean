module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Rate
import Mathlib.Tactic.Linarith

/-! # The normalized eight-point response equals the reflected trace experiment -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Matrix
open scoped ComplexOrder Matrix


open Frequency

variable {n h k l : ℕ}

abbrev Experiment (n h k l : ℕ) := ℤ → Box (Fin (h+1) → Angular.Bits n) k l → ℂ

def price (h k l : ℕ) : ℝ :=
  2 * ((h+1:ℕ):ℝ) * Flat.area (period 2 k) (period 2 l)

def massAt (x : Grid (Angular.Bits n) h k l) : ℂ :=
  (Real.exp (-(price h k l)) : ℂ) * ((spatial n (period 2 h)).path x : ℂ)

/-- A normalized periodic expectation. The copies are indexed by their
reflections, and each has its own integer time displacement. -/
def response (F : Experiment n h k l) (a : Fin 7 → ℤ) (j : ℤ) : ℂ :=
  ∑ x : Grid (Angular.Bits n) h k l, massAt x *
    ∏ i : Fin 8, value (slot i) (F ((Fin.cons j a : Fin 8 → ℤ) i)) x

theorem signed_trace (odd : Bool) (m : ℕ) (F : Experiment n h k l) :
    sample odd m 7 (fun a => signed odd m (response F a)) =
      (Real.exp (-(price h k l)) : ℂ) * (small (signal odd m F)).trace := by
  let g (x : Grid (Angular.Bits n) h k l) (i : Fin 8) (j : ℤ) := value (slot i) (F j) x
  refine Eq.trans (sampled_sum odd m 7 massAt g) ?_
  rw [small_trace]
  erw [Model.total, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [massAt, mul_assoc]
  erw [read_square, ← slot.prod_comp (fun v => value v (signal odd m F) x)]
  simp only [g,value_signal]

theorem small_bound (odd : Bool) (m : ℕ) (hm : 8*(mass+1) ≤ m) (F : Experiment n h k l)
    (G : (Fin 7 → ℤ) → ℤ → ℤ → ℤ → ℂ)
    (he : ∀ a, G a 0 0 = response F a)
    (hx : ∀ a, Inside m a → ∀ j : ℤ, j.natAbs ≤ 100*m →
      Samples (2*m) (Real.exp m) Slab.fraction (fun k => G a k 0 j))
    (hy : ∀ a, Inside m a → ∀ k : ℕ, m ≤ k → k ≤ 2*m →
      ∀ j : ℤ, j.natAbs ≤ 100*m →
        Samples (2*m) (Real.exp m) Slab.fraction (fun l => G a k l j))
    (ht : ∀ a, Inside m a → ∀ k : ℕ, m ≤ k → k ≤ 2*m →
      ∀ l : ℕ, m ≤ l → l ≤ 2*m →
        Samples (100*m) (Real.exp m) Slab.fraction (G a k l)) :
    ‖(small (signal odd m F)).trace‖ ≤ Real.exp (price h k l - 16*m) := by
  have hd := array_decay odd m hm G hx hy ht
  simp_rw [he] at hd
  rw [signed_trace,norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le] at hd
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-(price h k l)))
  refine hd.trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [Nat.cast_nonneg (α := ℝ) m]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
