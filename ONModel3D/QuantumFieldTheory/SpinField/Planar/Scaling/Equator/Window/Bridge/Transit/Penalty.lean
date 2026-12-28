module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Clock
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Insert the missing time penalty on a protected cube. Its high
moment pays for the event that the local time exceeds the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit

open MeasureTheory Finset
open NonGaussian.Relative (Clock)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : Clock Ω} {U V : Finset Site} {x y t : ℝ}

def weight (F : Clock Ω) (U : Finset Site) (t : ℝ) (h : Ω) :=
  Real.exp (-(t * F.spent U h))

def laplace (μ : Measure Ω) (F : Clock Ω) (U : Finset Site) (t : ℝ) :=
  ∫ h, weight F U t h ∂μ

def marked (μ : Measure Ω) (F : Clock Ω) (U V : Finset Site) (t : ℝ) :=
  ∫ h, F.spent V h * weight F U t h ∂μ

theorem weight_pos (F : Clock Ω) (U : Finset Site) (t : ℝ) (h : Ω) :
    0 < weight F U t h := Real.exp_pos _

theorem weight_le (ht : 0 ≤ t) (F : Clock Ω) (U : Finset Site) (h : Ω) :
    weight F U t h ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (F.nonneg _ _)))

theorem weight_integrable (μ : Measure Ω) [IsFiniteMeasure μ] (F : Clock Ω)
    (U : Finset Site) (ht : 0 ≤ t) : Integrable (weight F U t) μ := by
  have hm : Measurable (weight F U t) :=
    (measurable_const.mul (F.measurable U)).neg.exp
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun h => ?_)
  rw [Real.norm_of_nonneg (weight_pos ..).le]
  exact weight_le ht F U h

theorem marked_integrable (μ : Measure Ω) [IsFiniteMeasure μ] (F : Clock Ω)
    (U V : Finset Site) (ht : 0 ≤ t) :
    Integrable (fun h => F.spent V h * weight F U t h) μ := by
  have hm : Measurable (weight F U t) :=
    (measurable_const.mul (F.measurable U)).neg.exp
  refine Integrable.of_bound ((F.measurable V).mul hm).aestronglyMeasurable V.card
    (.of_forall fun h => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (F.nonneg ..) (weight_pos ..).le)]
  exact (mul_le_of_le_one_right (F.nonneg ..) (weight_le ht F U h)).trans (F.le_card ..)

theorem laplace_nonneg (μ : Measure Ω) (F : Clock Ω) (U : Finset Site) (t : ℝ) :
    0 ≤ laplace μ F U t := integral_nonneg fun _ => (weight_pos ..).le

theorem laplace_le (μ : Measure Ω) [IsFiniteMeasure μ] (F : Clock Ω)
    (U : Finset Site) (ht : 0 ≤ t) :
    laplace μ F U t ≤ μ.real Set.univ := by
  refine (integral_mono (weight_integrable μ F U ht) (integrable_const (1:ℝ))
    (weight_le ht F U)).trans_eq ?_
  rw [integral_const,smul_eq_mul,mul_one]

theorem restore_point (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) :
    x * Real.exp (-(t*y)) ≤
      Real.exp 1 * (x * Real.exp (-(t*(y+x)))) + t^m * x^(m+1) := by
  rcases le_total (t*x) 1 with h|h
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [mul_left_comm,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h])) hx
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [pow_succ,← mul_assoc,← mul_pow,mul_comm x]
  exact mul_le_mul_of_nonneg_right
    ((Real.exp_le_one_iff.mpr (by linarith only [mul_nonneg ht hy])).trans (one_le_pow₀ h)) hx

theorem restore (μ : Measure Ω) [IsFiniteMeasure μ] (F : Clock Ω)
    (hv : V ⊆ U) (ht : 0 ≤ t) (m : ℕ) :
    marked μ F (U \ V) V t ≤
      Real.exp 1 * marked μ F U V t + t^m * F.power μ V (m+1) := by
  unfold marked Clock.power
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    ((marked_integrable μ F U V ht).const_mul _) ((F.integrable_power μ V (m+1)).const_mul _)]
  refine integral_mono (marked_integrable μ F _ _ ht)
    (((marked_integrable μ F U V ht).const_mul _).add
      ((F.integrable_power μ V (m+1)).const_mul _)) (fun h => ?_)
  have he : F.spent (U \ V) h + F.spent V h = F.spent U h := sum_sdiff hv
  have hp := restore_point ht (F.nonneg V h) (F.nonneg (U \ V) h) m
  rw [he] at hp
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit
end
