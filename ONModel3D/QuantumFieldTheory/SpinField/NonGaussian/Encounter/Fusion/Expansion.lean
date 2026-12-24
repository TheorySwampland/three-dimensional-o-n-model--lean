module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Limit

/-! The one-visit kernel in large-charge/encounter.md (7). The two
negative labels can coincide with either or both positive labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ComplexConjugate

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- The unnormalized one-visit insertion. -/
def rawFusion (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) (x : Site) : ℝ :=
  ∑ a ∈ box R, ∑ c ∈ box R, Bridge.fourPoint ν a c x x

theorem rawFusion_eq_integral (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) (x : Site) :
    rawFusion ν R x = ∫ σ, ((Charge.total R σ)^2 * conj (XY.point (σ x) : ℂ)^2).re
      ∂ν.toMeasure := by
  let Z (i : Site) (σ : SpinConfiguration 2) := XY.point (σ i)
  let T (a c : Site) (σ : SpinConfiguration 2) :=
    XY.re (Z a σ * Z c σ / (Z x σ * Z x σ))
  have hz (i) : Continuous (Z i) := XY.point.continuous.comp (continuous_apply i)
  have hi (a c) : Integrable (T a c) ν.toMeasure := by
    have ht : Continuous (T a c) :=
      XY.continuous_re.comp (((hz a).mul (hz c)).div' ((hz x).mul (hz x)))
    exact ht.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ) : ((Charge.total R σ)^2 * conj (XY.point (σ x) : ℂ)^2).re =
      ∑ a ∈ box R, ∑ c ∈ box R, T a c σ := by
    rw [sq, Charge.total, Finset.sum_mul_sum]
    simp only [T, Z, Finset.sum_mul, Complex.re_sum, XY.re, div_eq_mul_inv, Circle.coe_mul,
      Circle.coe_inv_eq_conj, map_mul, sq]
  simp only [he]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun c _ => hi a c)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun c _ => hi a c)]
  rfl

/-- Factor out the same constant weight from both magnetic legs. -/
theorem fusion_eq_sum (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) (x : Site) :
    Charge.fusion ν R x = Charge.weight ν R ^ 2 *
      ∑ a ∈ box R, ∑ c ∈ box R, Bridge.fourPoint ν a c x x := by
  change Charge.fusion ν R x = Charge.weight ν R ^ 2 * rawFusion ν R x
  rw [rawFusion_eq_integral]
  simp only [Charge.fusion, Charge.window, mul_pow, ← Complex.ofReal_pow, mul_assoc,
    Complex.re_ofReal_mul, integral_const_mul]

theorem fusion_eq_div (hν : IsFreeBoundaryState β ν) (R : ℕ) (x : Site) :
    Charge.fusion ν R x = rawFusion ν R x / Charge.variance ν R := by
  rw [fusion_eq_sum, Charge.weight_sq hν, div_eq_inv_mul, rawFusion]

theorem point_fusion_nonneg (hν : IsFreeBoundaryState β ν) (a c x : Site) :
    0 ≤ Bridge.fourPoint ν a c x x := by
  rw [free_unique hν Threshold.free_boundary]
  exact Bridge.fourPoint_nonneg Threshold.beta_pos.le a c x x

theorem rawFusion_nonneg (hν : IsFreeBoundaryState β ν) (R : ℕ) (x : Site) :
    0 ≤ rawFusion ν R x :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => point_fusion_nonneg hν a c x

theorem fusion_nonneg (hν : IsFreeBoundaryState β ν) (R : ℕ) (x : Site) :
    0 ≤ Charge.fusion ν R x := by
  rw [fusion_eq_div hν]
  exact div_nonneg (rawFusion_nonneg hν R x) (Charge.variance_pos hν R).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter
end
