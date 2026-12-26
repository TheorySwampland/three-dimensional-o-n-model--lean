module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Power
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.RotorOrder
import Mathlib.Tactic.Ring

/-! Centered angular tests for the ordinary law of a finite charge
family, `centerstep/drift.md` (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift

open PhaseDiagram MeasureTheory

variable {I E : Type} [Fintype I] [Fintype E]

def G (q : E → XY.Charge I) (A : E → ℝ) := Real.log (XY.partition q A 1)

def M (q : E → XY.Charge I) (A : E → ℝ) (e : E) := A e * XY.fourier q A (q e)

def score (q : E → XY.Charge I) (A l : E → ℝ) (x : I → Circle) :=
  ∑ e, l e * (A e * XY.re (q e x) - M q A e)

def gap (q : E → XY.Charge I) (A : E → ℝ) (y : ℝ) :=
  G q (fun e => Real.exp (2*y) * A e) + G q (fun e => Real.exp (-2*y) * A e) - 2 * G q A

def change (A l : E → ℝ) (y : ℝ) (e : E) := (1 + y * l e) * A e

def moment (q : E → XY.Charge I) (A l : E → ℝ) (y : ℝ) :=
  XY.angleAverage q A 1 (fun x => Real.exp (y * score q A l x))

theorem continuous_score (q : E → XY.Charge I) (A l : E → ℝ) :
    Continuous (score q A l) :=
  continuous_finsetSum _ fun e _ => continuous_const.mul
    ((continuous_const.mul (XY.continuous_re.comp (map_continuous (q e)))).sub continuous_const)

theorem integral_coordinate (q : E → XY.Charge I) (A : E → ℝ) (e : E) :
    ∫ x, XY.re (q e x) * XY.angleWeight q A 1 x ∂XY.product I =
      XY.fourier q A (q e) * XY.partition q A 1 := by
  rw [XY.fourier_eq, XY.angleAverage, div_mul_cancel₀ _ (XY.partition_pos _ _ _).ne']
  simp only [XY.realTest, ContinuousMap.coe_mk, mul_one]

theorem integral_score (q : E → XY.Charge I) (A l : E → ℝ) :
    ∫ x, score q A l x * XY.angleWeight q A 1 x ∂XY.product I = 0 := by
  have hw := XY.continuous_angleWeight q A 1
  have hi {f : (I → Circle) → ℝ} (hf : Continuous f) : Integrable f (XY.product I) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc (e : E) := XY.continuous_re.comp (map_continuous (q e))
  simp only [score, Finset.sum_mul]
  rw [integral_finsetSum _]
  · refine Finset.sum_eq_zero fun e _ => ?_
    simp only [mul_assoc, sub_mul, integral_const_mul]
    have he : Integrable (fun x => A e * (XY.re (q e x) * XY.angleWeight q A 1 x))
        (XY.product I) := (hi ((hc e).mul hw)).const_mul _
    rw [integral_sub he ((hi hw).const_mul _), integral_const_mul, integral_const_mul,
      integral_coordinate, M, ← XY.partition, mul_assoc, sub_self, mul_zero]
  · exact fun e _ => hi ((continuous_const.mul
      ((continuous_const.mul (hc e)).sub continuous_const)).mul hw)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift
end
