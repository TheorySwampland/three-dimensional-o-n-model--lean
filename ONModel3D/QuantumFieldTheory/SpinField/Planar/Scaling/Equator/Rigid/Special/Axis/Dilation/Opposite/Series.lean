module

public import UniqueCFT.Analysis.Modular.Logarithm.Window
public import UniqueCFT.Analysis.Modular.Limit.Truncate
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Even truncations of the exponential series are lower bounds on the
whole line. On a bounded frequency window of a modular group this bounds
the alternating moments of a vector by its norm at imaginary time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Opposite

open UniqueCFT.Modular UniqueCFT.Modular.Logarithm UniqueCFT.Modular.Inclusion
open Complex MeasureTheory Filter Finset
open scoped InnerProductSpace Topology Nat

/-- The truncated exponential series. -/
def partialSum (n : ℕ) (x : ℝ) : ℝ := ∑ j ∈ range n, x^j / j !

private theorem derivative_partial (n : ℕ) (x : ℝ) :
    HasDerivAt (partialSum (n+1)) (partialSum n x) x := by
  induction n with
  | zero =>
    have h : partialSum (0+1) = fun _ => 1 := by funext y; simp [partialSum]
    rw [h]
    simpa [partialSum] using hasDerivAt_const x (1:ℝ)
  | succ n ih =>
    have h : partialSum (n+1+1) = fun y => partialSum (n+1) y + y^(n+1) / (n+1)! := by
      funext y
      simp only [partialSum, sum_range_succ _ (n+1)]
    rw [h]
    have hd := ih.add ((hasDerivAt_pow (n+1) x).div_const ((n+1)! : ℝ))
    refine hd.congr_deriv ?_
    rw [partialSum, partialSum, sum_range_succ, Nat.factorial_succ]
    push_cast
    have : ((n:ℝ)+1) ≠ 0 := by positivity
    have : ((n ! : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp

private theorem partial_zero (n : ℕ) : partialSum (n+1) 0 = 1 := by
  rw [partialSum, sum_range_succ']
  simp

theorem partial_le_exp (k : ℕ) (x : ℝ) : partialSum (2*k) x ≤ Real.exp x := by
  induction k generalizing x with
  | zero => simpa [partialSum] using (Real.exp_pos x).le
  | succ k ih =>
    let f (n : ℕ) (y : ℝ) := Real.exp y - partialSum n y
    have hd (n : ℕ) (y : ℝ) : HasDerivAt (f (n+1)) (f n y) y :=
      (Real.hasDerivAt_exp y).sub (derivative_partial n y)
    have hz (n : ℕ) : f (n+1) 0 = 0 := by simp only [f, Real.exp_zero, partial_zero, sub_self]
    have hm : Monotone (f (2*k+1)) := monotone_of_hasDerivAt_nonneg (hd (2*k))
      (fun y => sub_nonneg.mpr (ih y))
    suffices 0 ≤ f (2*k+1+1) x from sub_nonneg.mp this
    rw [← hz (2*k+1)]
    have hc : Continuous (f (2*k+1+1)) :=
      continuous_iff_continuousAt.mpr fun y => (hd _ y).continuousAt
    rcases le_total 0 x with h | h
    · refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hc.continuousOn
        (fun y _ => (hd _ y).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
        (Set.mem_Ici.mpr le_rfl) h h
      rw [interior_Ici] at hy
      rw [(hd _ y).deriv, ← hz (2*k)]
      exact hm (le_of_lt hy)
    · refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hc.continuousOn
        (fun y _ => (hd _ y).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
        h (Set.mem_Iic.mpr le_rfl) h
      rw [interior_Iic] at hy
      rw [(hd _ y).deriv, ← hz (2*k)]
      exact hm (le_of_lt hy)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : StandardSubspace E) (x : E)

private theorem window_moment (n j : ℕ) :
    (⟪low S n x, ((generator S n)^j : E →L[ℂ] E) (low S n x)⟫_ℂ).re =
      ∫ s, middle n s.val ^ 2 * frequency n s.val ^ j ∂spectral S x := by
  have hf : Continuous fun s : ℝ => middle n s ^ 2 * frequency n s ^ j := by fun_prop
  have he : low S n * ((generator S n)^j * low S n) =
      cfc (fun s : ℝ => middle n s ^ 2 * frequency n s ^ j) (transform S) := by
    rw [generator, low, ← cfc_pow _ _ _ (frequency_continuous n).continuousOn (transform_selfAdjoint S),
      ← cfc_mul _ _ _ (by fun_prop) (by fun_prop), ← cfc_mul _ _ _ (by fun_prop) (by fun_prop)]
    exact cfc_congr fun s _ => by ring
  rw [← re_inner_real_cfc S x hf.continuousOn, ← he]
  have ha : (low S n).adjoint = low S n := low_adjoint S n
  conv_rhs => rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, ha, mul_apply_eq_comp]

/-- Alternating moments on a window are bounded by the norm at imaginary time. -/
theorem window_series (n k : ℕ) (s : ℝ) :
    ∑ j ∈ range (2*k), (-(2*s))^j / j ! *
      (⟪low S n x, ((generator S n)^j : E →L[ℂ] E) (low S n x)⟫_ℂ).re ≤ ‖smooth S n (s * I) x‖ ^ 2 := by
  have hi (j : ℕ) : Integrable (fun u : spectrum ℝ (transform S) =>
      middle n u.val ^ 2 * frequency n u.val ^ j) (spectral S x) :=
    spectral_integrable S x (f := fun u => middle n u ^ 2 * frequency n u ^ j)
      (Continuous.continuousOn (by fun_prop))
  simp only [window_moment, norm_smooth_integral, ← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => (hi j).const_mul _]
  refine integral_mono (integrable_finsetSum _ fun j _ => (hi j).const_mul _)
    (spectral_integrable S x ((windowPower_continuous n _).norm.pow 2).continuousOn) fun u => ?_
  have he : ‖windowPower n (s * I) u.val‖ = Real.exp (-s * frequency n u.val) * middle n u.val := by
    rw [windowPower, norm_mul, norm_exp, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (middle_mem n u.val).1]
    congr 2
    rw [mul_assoc, ← mul_assoc I I, I_mul_I]
    simp
  have hs : ∑ j ∈ range (2*k), (-(2*s))^j / j ! * (middle n u.val ^ 2 * frequency n u.val ^ j) =
      middle n u.val ^ 2 * partialSum (2*k) (-(2*s) * frequency n u.val) := by
    rw [partialSum, mul_sum]
    exact sum_congr rfl fun j _ => by rw [mul_pow]; ring
  change ∑ j ∈ range (2*k), (-(2*s))^j / j ! * (middle n u.val ^ 2 * frequency n u.val ^ j) ≤ _
  rw [hs, he, mul_pow, ← Real.exp_natCast_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ((partial_le_exp k _).trans_eq ?_) (sq_nonneg _)
  congr 1
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Opposite
end
