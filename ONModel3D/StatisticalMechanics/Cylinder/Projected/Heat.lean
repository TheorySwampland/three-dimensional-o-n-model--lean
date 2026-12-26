module

public import ONModel3D.StatisticalMechanics.Cylinder.Projected.Bound
public import ONModel3D.StatisticalMechanics.Cylinder.Projected.Series
public import ONModel3D.StatisticalMechanics.Cylinder.Projected.Extraction
public import ONModel3D.StatisticalMechanics.Cylinder.Spectral.Result
import Mathlib.Tactic

/-! Haar projection of the twisted heat expansion. Absolute domination
comes from the ordinary vacuum-normalized trace at the same time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Projected

open MeasureTheory
open Spectral (level)
open LinearMap (trace)
open scoped ComplexConjugate

variable {N d L : ℕ+} {β b : ℝ} {R : Action N d} {m : ℕ}

theorem summand_sum (hβ : 0 ≤ β) (hv : IsVacuumValue N L β b) (hm : 0 < m)
    (R : Action N d) (g : GroupO N) (y : Square L) :
    HasSum (fun E : ℝ => (Real.exp (-((2*m:ℕ) : ℝ) * E) : ℂ) * summand β b R E g y)
      (conj (trace ℂ _ (R g)) * Spectral.twist β b m (Copy.combined g y)) := by
  have h := Spectral.twisted hβ hv hm (Copy.combined g y) (Copy.combined_preserving g y)
    (Copy.kernel_combined β g y)
  refine (h.mul_left (conj (trace ℂ _ (R g)))).congr_fun fun E => ?_
  rw [summand,Copy.action_mul_pull,mul_left_comm]

theorem component_sum (hβ : 0 ≤ β) (hv : IsVacuumValue N L β b)
    (hR : IsType R) (hm : 0 < m) (y : Square L) :
    HasSum (fun E : ℝ => (Real.exp (-((2*m:ℕ) : ℝ) * E) : ℂ) * component β b R E y)
      (F β b R m y) := by
  let w (E : ℝ) := Real.exp (-((2*m:ℕ) : ℝ) * E)
  let q (E : ℝ) (g : GroupO N) := (w E : ℂ) * summand β b R E g y
  have hs := (Spectral.ordinary hβ hv (m := 2 * m) (by omega)).summable.mul_left (d.val : ℝ)
  have he (E : ℝ) (g : GroupO N) :
      ‖q E g‖ ≤ (d.val : ℝ) * (Module.finrank ℂ (level N L β b E) * w E) := by
    have hw : 0 ≤ w E := (Real.exp_pos _).le
    unfold q
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw,
      mul_comm (w E),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (summand_le hv.1 hR g y) hw
  have h := integral_series (μ := Character.haar (GroupO N)) (f := q) hs
    (fun E => ((integrable_summand hv.1 hR y).const_mul _).aestronglyMeasurable)
    he (fun g => summand_sum hβ hv hm R g y)
  refine h.congr_fun fun E => ?_
  unfold q component
  rw [integral_const_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Projected
end
