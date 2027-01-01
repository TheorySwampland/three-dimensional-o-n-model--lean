module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Budget
import Mathlib.Tactic.Linarith

/-! A moderate scalar orbit is integrable against each shifted kernel. The symmetric truncations converge to the full Gaussian test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear

open Filter MeasureTheory Set
open Complex (I)
open Real (exp)
open scoped Topology Real ComplexConjugate

variable {n : ℕ} {z w : ℂ} {s t L : ℝ}

variable {a : ℝ → ℂ}

def average (a : ℝ → ℂ) (n : ℕ) (z : ℂ) (L : ℝ) :=
  ∫ t in Icc (-L) L, weight n z t * a t

theorem integrable_product (ha : Moderate a) (n : ℕ) (z : ℂ) :
    Integrable fun t => weight n z t * a t := by
  obtain ⟨hc,B,_,hb⟩ := ha
  refine ((integrable_density n z).mul_const (exp (B+B^2))).mono'
    ((continuous_weight n z).mul hc).aestronglyMeasurable (.of_forall fun t => ?_)
  rw [norm_mul]
  refine (mul_le_mul (decay n z t) (hb t) (norm_nonneg _)
    (mul_nonneg (nonnegative ..) (Real.exp_pos _).le)).trans ?_
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (nonnegative ..)
  rw [Real.exp_le_exp]
  nlinarith only [sq_abs t,sq_nonneg (|t| - 2*B),sq_nonneg t]

theorem tendsto_average (ha : Moderate a) (hn : 0 < n) (z : ℂ) :
    Tendsto (average a n z) atTop (𝓝 (test a n z)) := by
  have hm : Monotone (fun L : ℝ => Icc (-L) L) :=
    fun _ _ h => Icc_subset_Icc (neg_le_neg h) h
  have he : (⋃ L : ℝ, Icc (-L) L) = univ := by
    apply eq_univ_of_forall
    exact fun t => mem_iUnion.mpr ⟨|t|,abs_le.mp le_rfl⟩
  have hi := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Icc) hm
    (integrable_product ha n z).integrableOn
  rw [he,setIntegral_univ,test_value hn] at hi
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end
