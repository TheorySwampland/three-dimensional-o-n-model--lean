module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Weaken
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Laplace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Vary a finite family of couplings along a line. The derivative of the
log partition function is a sum of the corresponding expectations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

variable {I E : Type} {A d : E → ℝ}

def decrease (A d : E → ℝ) (t : ℝ) (e : E) : ℝ := A e - t * d e

@[simp] theorem decrease_zero (A d : E → ℝ) : decrease A d 0 = A := by
  funext e
  simp [decrease]

theorem decrease_mem (hd : ∀ e, 0 ≤ d e) (ha : ∀ e, d e ≤ A e)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (e : E) :
    decrease A d t e ∈ Set.Icc 0 (A e) :=
  ⟨sub_nonneg.mpr ((mul_le_of_le_one_left (hd e) ht.2).trans (ha e)),
    sub_le_self _ (mul_nonneg ht.1 (hd e))⟩

variable [Fintype E]

def tiltExponent (q : E → Charge I) (d : E → ℝ) (v : E → Circle) : C(I → Circle,ℝ) :=
  ⟨fun x => -∑ e, d e * re (q e x * v e),
    (continuous_finsetSum _ fun e _ =>
      continuous_const.mul (realTest (q e) (v e)).continuous).neg⟩

theorem tiltExponent_apply (q : E → Charge I) (d : E → ℝ) (v : E → Circle) (x : I → Circle) :
    tiltExponent q d v x = -∑ e, d e * re (q e x * v e) := rfl

theorem angleWeight_decrease (q : E → Charge I) (A d : E → ℝ)
    (v : E → Circle) (t : ℝ) (x : I → Circle) :
    angleWeight q (decrease A d t) v x =
      angleWeight q A v x * Real.exp (t * tiltExponent q d v x) := by
  rw [angleWeight,angleWeight,← Real.exp_add,tiltExponent_apply,
    mul_neg,← sub_eq_add_neg,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply congrArg Real.exp
  exact Finset.sum_congr rfl fun e _ => by rw [decrease,sub_mul,mul_assoc]

variable [Fintype I]

theorem partition_deriv (q : E → Charge I) (A d : E → ℝ) (v : E → Circle) (t : ℝ) :
    HasDerivAt (fun s => partition q (decrease A d s) v)
      (∫ x, tiltExponent q d v x * angleWeight q (decrease A d t) v x ∂product I) t := by
  simp only [partition,angleWeight_decrease]
  exact Laplace.hasDerivAt_integral (product I) ⟨_,continuous_angleWeight q A v⟩ (tiltExponent q d v) t

theorem integral_tiltExponent (q : E → Charge I) (A d : E → ℝ) (v : E → Circle) :
    (∫ x, tiltExponent q d v x * angleWeight q A v x ∂product I) / partition q A v =
      -∑ e, d e * angleAverage q A v (realTest (q e) (v e)) := by
  let F := fun e => realTest (q e) (v e)
  let W := angleWeight q A v
  have hi (e) : Integrable (fun x => d e * (F e x * W x)) (product I) :=
    (continuous_const.mul ((F e).continuous.mul (continuous_angleWeight q A v))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  change (∫ x, (-∑ e, d e * F e x) * W x ∂product I) / _ = _
  simp only [neg_mul,Finset.sum_mul,mul_assoc,integral_neg]
  rw [integral_finsetSum _ (fun e _ => hi e),neg_div,Finset.sum_div]
  simp only [F,W,integral_const_mul,angleAverage,mul_div_assoc]

theorem log_partition_deriv (q : E → Charge I) (A d : E → ℝ) (v : E → Circle) (t : ℝ) :
    HasDerivAt (fun s => Real.log (partition q (decrease A d s) v))
      (-∑ e, d e * angleAverage q (decrease A d t) v (realTest (q e) (v e))) t := by
  have h := (partition_deriv q A d v t).log (partition_pos _ _ _).ne'
  rwa [integral_tiltExponent] at h

omit [Fintype I] in
theorem tiltExponent_bound (q : E → Charge I) (hd : ∀ e, 0 ≤ d e) (v : E → Circle)
    (x : I → Circle) : |tiltExponent q d v x| ≤ ∑ e, d e := by
  rw [tiltExponent_apply,abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [abs_mul,abs_of_nonneg (hd e)]
  exact mul_le_of_le_one_right (hd e)
    ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _))

theorem partition_bounds (q : E → Charge I) (A : E → ℝ) (hd : ∀ e, 0 ≤ d e)
    (v : E → Circle) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    partition q (decrease A d t) v ∈
      Set.Icc (Real.exp (-∑ e, d e) * partition q A v) (Real.exp (∑ e, d e) * partition q A v) := by
  have hi (B : E → ℝ) := (continuous_angleWeight q B v).integrable_of_hasCompactSupport
    (μ := product I) (.of_compactSpace _)
  have hx (x : I → Circle) : |t * tiltExponent q d v x| ≤ ∑ e, d e := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (tiltExponent_bound q hd v x)
  unfold partition
  rw [← integral_const_mul,← integral_const_mul]
  constructor
  · refine integral_mono ((hi A).const_mul _) (hi _) (fun x => ?_)
    rw [angleWeight_decrease,mul_comm (angleWeight q A v x)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp (hx x)).1)
      (Real.exp_pos _).le
  · refine integral_mono (hi _) ((hi A).const_mul _) (fun x => ?_)
    rw [angleWeight_decrease,mul_comm (angleWeight q A v x)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp (hx x)).2)
      (Real.exp_pos _).le

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
