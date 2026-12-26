module

public import ONModel3D.StatisticalMechanics.Susceptibility.Field

/-! Edge and endpoint counts of an oriented path. The path can revisit an edge
in either direction. Gradient tests only see its signed traversals. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path

variable {V E : Type} [Fintype E] {s t : E → V}

structure Route (s t : E → V) where
  start : V
  stop : V
  flow : E → ℝ
  count : E → ℝ
  flow_abs_le_count : ∀ e, |flow e| ≤ count e
  gradient : ∀ f : V → ℝ, ∑ e, flow e * (f (t e) - f (s e)) = f stop - f start

namespace Route

variable (P : Route s t)

def line (b : E → ℝ) : ℝ := ∑ e, P.flow e * b e

theorem count_nonneg (e : E) : 0 ≤ P.count e :=
  (abs_nonneg _).trans (P.flow_abs_le_count e)

variable [DecidableEq V]

def legs (x : V) : ℝ :=
  (if P.start = x then 1 else 0) + (if P.stop = x then 1 else 0)

def visit (x : V) : ℝ :=
  ∑ e, P.count e * ((if s e = x then 1 else 0) + (if t e = x then 1 else 0))

theorem legs_nonneg (x : V) : 0 ≤ P.legs x := by
  unfold legs
  positivity

theorem visit_nonneg (x : V) : 0 ≤ P.visit x := by
  exact Finset.sum_nonneg fun e _ => mul_nonneg (P.count_nonneg e) (by positivity)

theorem sum_legs [Fintype V] (f : V → ℝ) :
    ∑ x, P.legs x * f x = f P.start + f P.stop := by
  simp [legs, add_mul, Finset.sum_add_distrib]

theorem sum_visit [Fintype V] (f : V → ℝ) :
    ∑ x, P.visit x * f x = ∑ e, P.count e * (f (s e) + f (t e)) := by
  simp only [visit, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [mul_assoc, add_mul, ← Finset.mul_sum, Finset.sum_add_distrib]

end Route

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path
end
