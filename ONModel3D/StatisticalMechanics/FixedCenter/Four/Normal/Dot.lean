module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal.Moment

/-! Algebra of an oriented planar bond. Reversing the orientation
negates the tilt. Equal tilts cancel in the two factors of a variance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal

open MeasureTheory ProbabilityTheory PhaseDiagram
open scoped ComplexConjugate ENNReal NNReal

variable {v s β : ℝ}

open QuantumFieldTheory.SpinField.Critical.Charge (coord)

theorem dot_bond {N : ℕ+} (i j : Fin N) (a : ℝ) (x y : Spin N) :
    dot a (coord i j x) (coord i j y) = Trace.bond i j a x y := rfl

theorem dot_neg (a : ℝ) (z w : ℂ) : dot (-a) z w = dot a w z := by
  rw [dot, dot, neg_neg]
  ring

theorem dot_zero (z w : ℂ) : dot 0 z w = ((z * conj w).re : ℂ) := by
  have h := Complex.add_conj (z * conj w)
  rw [map_mul, starRingEnd_self_apply] at h
  simp only [dot, neg_zero, Real.exp_zero]
  push_cast at h ⊢
  linear_combination h / 2

theorem dot_add (a : ℝ) (z w y : ℂ) :
    dot a (z+w) y = dot a z y + dot a w y := by
  simp only [dot, map_add]
  ring

theorem dot_sub (a : ℝ) (z w y : ℂ) :
    dot a (z-w) y = dot a z y - dot a w y := by
  simp only [dot, map_sub]
  ring

theorem dot_mul (a : ℝ) (z w y : ℂ) :
    dot a (z*w) y = dot a w (y * conj z) := by
  simp only [dot, map_mul, starRingEnd_self_apply]
  ring

def forward (a : ℝ) (w : ℂ) := ((Real.exp (-a) / 2 : ℝ) : ℂ) * conj w

def backward (a : ℝ) (w : ℂ) := ((Real.exp a / 2 : ℝ) : ℂ) * w

theorem linear (a : ℝ) (z w : ℂ) :
    dot a z w = forward a w * z + backward a w * conj z := by
  unfold dot forward backward
  ring

theorem square (z : ℂ) : (‖z‖ : ℂ)^2 = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem diagonal (a : ℝ) (w : ℂ) :
    4 * (forward a w * backward a w) = (‖w‖ : ℂ)^2 := by
  have he : (Real.exp (-a) : ℂ) * (Real.exp a : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  unfold forward backward
  push_cast at he ⊢
  rw [square]
  linear_combination (w * conj w) * he

theorem mixed (a : ℝ) (z w : ℂ) :
    2 * (forward 0 z * backward a w + forward a w * backward 0 z) = dot a z w := by
  simp only [forward, backward, dot, neg_zero, Real.exp_zero]
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal
end
