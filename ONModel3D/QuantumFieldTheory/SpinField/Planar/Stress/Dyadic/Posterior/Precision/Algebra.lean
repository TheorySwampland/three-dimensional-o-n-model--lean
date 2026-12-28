module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Definition

/-! Two conditional cancellations at a fixed realized report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision

variable {Ω K : Type} [MeasurableSpace Ω] [Fintype K]
    {μ : ProbabilityMeasure Ω} {S V : K → Ω → ℝ} {X Y : Ω → ℝ}

def covariance (P : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  (∫ x, X x * Y x ∂P) - (∫ x, X x ∂P) * ∫ x, Y x ∂P

def centered (P : Measure Ω) (X : Ω → ℝ) (x : Ω) : ℝ := X x - ∫ z, X z ∂P

def slope (S V : K → Ω → ℝ) (y : K → ℝ) (x z : Ω) : ℝ :=
  ∑ i, (y i - S i z) * (V i z - V i x)

def drift (P : Measure Ω) (S V : K → Ω → ℝ) (y : K → ℝ) (x : Ω) : ℝ :=
  ∫ z, slope S V y x z ∂P

def response (P : Measure Ω) (S V : K → Ω → ℝ) (X : Ω → ℝ) (y : K → ℝ) (x : Ω) : ℝ :=
  ∫ z, centered P X z * slope S V y x z ∂P

def gainSlope (P : Measure Ω) (S V : K → Ω → ℝ) (X : Ω → ℝ) (y : K → ℝ) (x : Ω) : ℝ :=
  2 * (centered P X x * response P S V X y x)

variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]

private theorem ci {P : Measure Ω} [IsFiniteMeasure P] (hx : Continuous X) :
    Integrable X P :=
  hx.integrable_of_hasCompactSupport (.of_compactSpace _)

variable (P : Measure Ω) [IsProbabilityMeasure P]

private theorem double_mean (hx : Continuous X)
    (hF : ∀ i, Continuous (S i)) (hG : ∀ i, Continuous (V i)) :
    (∫ x, X x * (∫ z, ∑ i, S i z * (V i z - V i x) ∂P) ∂P) =
    ∑ i, ((∫ x, X x ∂P) * (∫ z, S i z * V i z ∂P) -
      (∫ x, X x * V i x ∂P) * ∫ z, S i z ∂P) := by
  let a (i : K) := ∫ z, S i z * V i z ∂P
  let b (i : K) := ∫ z, S i z ∂P
  have h (x : Ω) :
      X x * (∫ z, ∑ i, S i z * (V i z - V i x) ∂P) =
      ∑ i, (X x * a i - X x * V i x * b i) := by
    rw [integral_finsetSum _ (fun i _ => ci ((hF i).fun_mul ((hG i).fun_sub continuous_const))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_sub (S i _)]
    rw [integral_sub (ci ((hF i).fun_mul (hG i))) (ci ((hF i).fun_mul continuous_const)),
      integral_mul_const]
    dsimp only [a, b]
    ring
  simp_rw [h]
  have ha (i) : Integrable (fun x => X x * a i) P := (ci hx).mul_const _
  have hb (i) : Integrable (fun x => X x * V i x * b i) P := (ci (hx.mul (hG i))).mul_const _
  rw [integral_finsetSum _ (fun i _ => show Integrable (fun x => X x * a i - X x * V i x * b i) P
    from (ha i).sub (hb i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sub (ha i) (hb i), integral_mul_const, integral_mul_const]

private theorem residual_mean (hX : Continuous X) (hY : Continuous Y) (a : ℝ) :
    (∫ x, (a - X x) * Y x ∂P) = a * (∫ x, Y x ∂P) - ∫ x, X x * Y x ∂P := by
  simp only [sub_mul]
  rw [integral_sub (ci (continuous_const.fun_mul hY)) (ci (hX.fun_mul hY)), integral_const_mul]

theorem integral_drift (hS : ∀ i, Continuous (S i)) (hV : ∀ i, Continuous (V i)) (y : K → ℝ) :
    (∫ x, drift P S V y x ∂P) = -(∑ i, covariance P (S i) (V i)) := by
  have h := double_mean P (X := fun _ => 1) continuous_const
    (S := fun i x => y i - S i x) (fun i => continuous_const.sub (hS i)) hV
  simp only [one_mul, integral_const, probReal_univ, one_smul] at h
  refine h.trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [residual_mean P (hS i) (hV i), integral_sub (integrable_const _) (ci (hS i)),
    integral_const, probReal_univ, one_smul]
  unfold covariance
  ring

theorem integral_centered (hX : Continuous X) : (∫ x, centered P X x ∂P) = 0 := by
  unfold centered
  rw [integral_sub (ci hX) (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

theorem centered_mul (hX : Continuous X) (hY : Continuous Y) :
    (∫ x, centered P X x * Y x ∂P) = covariance P X Y := by
  simp only [centered, sub_mul]
  rw [integral_sub (ci (hX.fun_mul hY)) (ci (continuous_const.fun_mul hY)), integral_const_mul]
  rfl

private theorem centered_residual (hX : Continuous X) (hY : Continuous Y) (a : ℝ) :
    (∫ x, centered P X x * (a - Y x) ∂P) = -covariance P X Y := by
  have hx : Continuous (centered P X) := hX.fun_sub continuous_const
  simp only [mul_sub]
  rw [integral_sub (ci (hx.fun_mul continuous_const)) (ci (hx.fun_mul hY)), integral_mul_const,
    integral_centered P hX, centered_mul P hX hY, zero_mul, zero_sub]

theorem integral_gainSlope (hS : ∀ i, Continuous (S i)) (hV : ∀ i, Continuous (V i))
    (hX : Continuous X) (y : K → ℝ) :
    (∫ x, gainSlope P S V X y x ∂P) =
      2 * ∑ i, covariance P X (S i) * covariance P X (V i) := by
  have hx : Continuous (centered P X) := hX.fun_sub continuous_const
  have h := double_mean P hx (S := fun i x => centered P X x * (y i - S i x))
    (fun i => hx.mul (continuous_const.sub (hS i))) hV
  simp only [mul_assoc (centered P X _), ← Finset.mul_sum, integral_centered P hX, zero_mul,
    zero_sub, centered_mul P hX (hV _), centered_residual P hX (hS _)] at h
  unfold gainSlope
  rw [integral_const_mul]
  apply congrArg ((2 : ℝ) * ·)
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  ring

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
