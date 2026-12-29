module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Moving a signed probe between equal outer heat intervals -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Filter Complex Metric Set
open scoped Topology

/-- Error per unit amplitude of the displaced matrix. -/
def allowance (m L : ℕ) : ℝ :=
  8*(mass+1)*Real.exp (-(m:ℝ)) + 2*slope*(((m:ℝ)+1)/((L:ℝ)+1))

theorem allowance_nonneg (m L : ℕ) : 0 ≤ allowance m L := by
  have ha := mass_pos
  have hs := slope_pos
  unfold allowance
  positivity

private theorem collect (odd : Bool) {m L : ℕ} (hL : 1400*m ≤ L)
    {x : ℝ} (hx : 0 ≤ x) :
    2 * (3/4 : ℝ)^(L-100*m) * x * (∑ j ∈ Finset.range (100*m+1), ‖(test odd m).coeff j‖) +
      2 * (slope*(m+1))*x*(1/((L:ℝ)+1)) ≤ allowance m L * x := by
  have h := mul_le_mul_of_nonneg_right (test_damped odd hL) hx
  unfold allowance
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E] (A : E →L[ℂ] E) (hp : A.IsPositive) (hn : ‖A‖ ≤ 1)
  (odd : Bool) {m L : ℕ}

include hp hn in
theorem left_bound (hL : 1400*m ≤ L) (X : E →L[ℂ] E) :
    ‖leftError (test odd m) (100*m) L A X‖ ≤ allowance m L * ‖X‖ :=
  (leftError_bound A hp hn _ (test_degree odd m) (by omega)
    (mul_nonneg slope_pos.le (by positivity : (0:ℝ) ≤ m+1))
    (fun _ hx _ hy => test_lipschitz odd m hx hy) X).trans
      (collect odd hL (norm_nonneg _))

include hp hn in
theorem right_bound (hL : 1400*m ≤ L) (X : E →L[ℂ] E) :
    ‖rightError (test odd m) (100*m) L A X‖ ≤ allowance m L * ‖X‖ :=
  (rightError_bound A hp hn _ (test_degree odd m) (by omega)
    (mul_nonneg slope_pos.le (by positivity : (0:ℝ) ≤ m+1))
    (fun _ hx _ hy => test_lipschitz odd m hx hy) X).trans
      (collect odd hL (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
