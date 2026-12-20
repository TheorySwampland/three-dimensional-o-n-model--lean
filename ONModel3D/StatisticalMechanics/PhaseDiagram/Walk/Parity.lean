module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic

/-! Binomial moment convolution for two even distributions, as in the
coordinate expansion of ising-ii/random.md, lines 126–132. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

def convolution (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), a j * b (n-j) * (n.choose j : ℝ)

theorem sum_even {a : ℕ → ℝ} (ha : ∀ j, a (2*j+1) = 0) (n : ℕ) :
    (∑ j ∈ Finset.range (2*n), a j) = ∑ j ∈ Finset.range n, a (2*j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, Finset.sum_range_succ, ha, add_zero,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]

theorem convolution_odd {a b : ℕ → ℝ} (ha : ∀ j, a (2*j+1) = 0)
    (hb : ∀ j, b (2*j+1) = 0) (n : ℕ) : convolution a b (2*n+1) = 0 := by
  let f (j : ℕ) := a j * b (2*n+1-j) * ((2*n+1).choose j : ℝ)
  have hf (j : ℕ) : f (2*j+1) = 0 := by simp [f, ha]
  unfold convolution
  rw [show 2*n+1+1 = 2*(n+1) by omega, sum_even hf]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  simp only [f, show 2*n+1-2*j = 2*(n-j)+1 by omega, hb, mul_zero, zero_mul]

theorem convolution_even {a : ℕ → ℝ} (ha : ∀ j, a (2*j+1) = 0)
    (b : ℕ → ℝ) (n : ℕ) :
    convolution a b (2*n) =
      ∑ j ∈ Finset.range (n+1), a (2*j) * b (2*(n-j)) * ((2*n).choose (2*j) : ℝ) := by
  let f (j : ℕ) := a j * b (2*n-j) * ((2*n).choose j : ℝ)
  have hf (j : ℕ) : f (2*j+1) = 0 := by simp [f, ha]
  have he := sum_even hf (n+1)
  rw [show 2*(n+1) = 2*n+1+1 by omega, Finset.sum_range_succ, hf, add_zero] at he
  simpa only [convolution, f, Nat.mul_sub] using he

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
end
end
