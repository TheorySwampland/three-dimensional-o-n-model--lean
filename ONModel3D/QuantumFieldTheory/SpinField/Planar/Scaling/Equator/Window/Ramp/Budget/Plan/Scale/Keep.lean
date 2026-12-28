module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Stop
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Probabilities of surviving each stage or stopping there. The mass
of all terminal survivors is small even after paying for every initial
candidate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale

open Finset

def keep (α h : ℝ) (Q D : ℝ → ℝ) (N x : ℝ) :=
  N^(-(k α Q D (x+h) - k α Q D x))

def survive (α h : ℝ) (Q D : ℝ → ℝ) (N : ℝ) (i : ℕ) :=
  N^(-k α Q D (i*h))

def exitMass (α h : ℝ) (Q D : ℝ → ℝ) (N : ℝ) (i : ℕ) :=
  survive α h Q D N i * (1 - keep α h Q D N (i*h))

variable {N α h x : ℝ} {Q D : ℝ → ℝ} {J f i : ℕ}

theorem keep_pos (hn : 0 < N) (α h : ℝ) (Q D : ℝ → ℝ) (x : ℝ) :
    0 < keep α h Q D N x := Real.rpow_pos_of_pos hn _

theorem survive_pos (hn : 0 < N) (α h : ℝ) (Q D : ℝ → ℝ) (i : ℕ) :
    0 < survive α h Q D N i := Real.rpow_pos_of_pos hn _

theorem survive_succ (hn : 0 < N) (α h : ℝ) (Q D : ℝ → ℝ) (i : ℕ) :
    survive α h Q D N (i+1) = survive α h Q D N i * keep α h Q D N (i*h) := by
  rw [survive,survive,keep,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← Real.rpow_add hn]
  congr 1
  ring

namespace Profile

variable (a : Profile α h Q D)
include a

theorem keep_bound (hn : 1 ≤ N) (hx : 0 ≤ x) (hy : x+h ≤ 1) :
    N^(-(3*h)) ≤ keep α h Q D N x ∧ keep α h Q D N x ≤ N^(-h) :=
  ⟨Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (a.k_step hx hy).2),
    Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (a.k_step hx hy).1)⟩

theorem keep_lt_one (hn : 1 < N) (hx : 0 ≤ x) (hy : x+h ≤ 1) :
    keep α h Q D N x < 1 :=
  (a.keep_bound hn.le hx hy).2.trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg hn (neg_neg_of_pos a.width))

theorem survive_zero (N : ℝ) : survive α h Q D N 0 = 1 := by
  rw [survive,Nat.cast_zero,zero_mul,a.k_zero,neg_zero,Real.rpow_zero]

theorem product (hn : 0 < N) (i : ℕ) :
    ∏ j ∈ range i, keep α h Q D N (j*h) = survive α h Q D N i := by
  induction i with
  | zero => rw [prod_range_zero,a.survive_zero]
  | succ i ih => rw [prod_range_succ,ih,survive_succ hn]

theorem total (hn : 0 < N) (i : ℕ) :
    (∑ j ∈ range i, exitMass α h Q D N j) + survive α h Q D N i = 1 := by
  induction i with
  | zero => rw [sum_range_zero,zero_add,a.survive_zero]
  | succ i ih =>
    rw [sum_range_succ,survive_succ hn,exitMass,mul_sub,mul_one,add_assoc,sub_add_cancel]
    exact ih

end Profile

namespace Stop

variable (s : Stop α J Q D f)
include s

theorem active (hi : i < f) :
    0 ≤ (i:ℝ)*step J ∧ (i:ℝ)*step J + step J ≤ (f:ℝ)*step J := by
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : ((i+1:ℕ):ℝ) ≤ f) s.width.le
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at h
  exact ⟨mul_nonneg (Nat.cast_nonneg _) s.width.le,h⟩

theorem exit_pos (hn : 1 < N) (hi : i < f) : 0 < exitMass α (step J) Q D N i :=
  mul_pos (survive_pos (zero_lt_one.trans hn) ..)
    (sub_pos.mpr (s.keep_lt_one hn (s.active hi).1 ((s.active hi).2.trans s.unit)))

theorem terminal (hn : 1 ≤ N) :
    N^(d α D) * survive α (step J) Q D N f ≤ N^(-epsilon α) := by
  rw [survive,← Real.rpow_add (zero_lt_one.trans_le hn)]
  exact Real.rpow_le_rpow_of_exponent_le hn (by linarith only [s.reached])

end Stop

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
end
