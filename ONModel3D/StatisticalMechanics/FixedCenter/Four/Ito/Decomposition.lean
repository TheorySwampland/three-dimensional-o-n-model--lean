module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito.Remainder
import Mathlib.Tactic

/-! Exact decomposition into the Taylor remainder, centered quadratic increments
and an endpoint correction. The last term is the only effect of replacing a
forward noise increment by the reverse innovation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito

open Mesh Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def innovation (Δ : ℝ) (i j : ι) (y : State ι) := y i * y j - if i = j then Δ else 0

def centered (Δ : ℝ) (A : ι → ι → ℝ) (y : State ι) :=
  ∑ i, ∑ j, A i j * innovation Δ i j y

theorem centered_eq (Δ : ℝ) (A : ι → ι → ℝ) (y : State ι) :
    centered Δ A y = quad A y - Δ * ∑ i, A i i := by
  simp only [centered, innovation, quad, mul_sub, sum_sub_distrib, mul_ite, mul_zero,
    sum_ite_eq, mem_univ, ite_true, sum_mul, mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · exact sum_congr rfl fun i _ => mul_comm _ _

variable {b : ℝ} {n : ℕ} (f : Scalar ι) (V : Vector ι)

def rest (b : ℝ) (n : ℕ) (j : Fin (2*n)) (W : Sample (2*n) ι) : ℝ :=
  remainder f V (time b n j.val) (size b n) (X W j.val) (W j)

def fluctuation (b : ℝ) (n : ℕ) (j : Fin (2*n)) (W : Sample (2*n) ι) : ℝ :=
  centered (size b n) (coefficient f V (time b n j.val) (X W j.val)) (W j)

def boundary (b : ℝ) (n : ℕ) (W : Sample (2*n) ι) (k : ℕ) : ℝ :=
  size b n * radial V (time b n k) (X W k)

omit [DecidableEq ι] in
theorem reverse_eq (hb : 0 < b) (hn : 0 < n) (W : Sample (2*n) ι) (j : Fin (2*n)) :
    ∑ i, V (time b n (j.val+1)) (X W (j.val+1)) i * Mesh.residual W j i =
      boundary V b n W (j.val+1) -
        ∑ i, V (time b n (j.val+1)) (X W (j.val+1)) i * W j i := by
  rw [boundary, radial, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [residual_eq hb hn]
  ring

theorem trace_eq (s : ℝ) (x : State ι) :
    drift f V s x = dt f s x + (∑ i, coefficient f V s x i i) + radial V s x := by
  simp only [drift, coefficient, sum_sub_distrib, ← sum_div]
  ring

theorem change_eq (hb : 0 < b) (hn : 0 < n) (W : Sample (2*n) ι) (j : Fin (2*n)) :
    change f V b n W j =
      rest f V b n j W + fluctuation f V b n j W +
      (boundary V b n W (j.val+1) - boundary V b n W j.val) := by
  dsimp only [change]
  rw [reverse_eq V hb hn, trace_eq, rest, fluctuation, centered_eq, remainder,
    boundary, boundary, time_succ b n j.val, X_succ W j]
  simp only [sub_mul, sum_sub_distrib]
  ring

theorem error_eq (hb : 0 < b) (hn : 0 < n) (W : Sample (2*n) ι) :
    error f V b n W =
      (∑ j ∈ later n, rest f V b n j W) + (∑ j ∈ later n, fluctuation f V b n j W) +
      (boundary V b n W (2*n) - boundary V b n W n) := by
  simp only [error, change_eq f V hb hn, sum_add_distrib, telescope (boundary V b n W)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito
end
