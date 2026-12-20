module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Root
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Replica
public import Mathlib.MeasureTheory.Integral.Prod
import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.SquareBound
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! The replica exponential bound of longitudinal-zero/sparse.md, lines 48–60.
The covariance of the transformed variable is bounded by K². The Gaussian
square estimate applies for either sign of the overlap parameter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open MeasureTheory QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace

variable {I Ω : Type*} [Fintype I] [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  {Z : Ω → EuclideanSpace ℝ I} {K : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I} {L : ℝ}

theorem replica_exp_le (hZ : Continuous Z) (h : K.IsSymmetric)
    (hp : ∀ v, 0 ≤ ⟪v,K v⟫_ℝ) (hu : ∀ v, ⟪v,K v⟫_ℝ ≤ L * ‖v‖^2)
    (hm : ∀ v, (∫ x, Real.exp ⟪v,Z x⟫_ℝ ∂μ) ≤ Real.exp (⟪v,K v⟫_ℝ / 2))
    (s : ℝ) (hs : s^2 * L^2 ≤ 1/2) :
    (∫ x, ∫ y, Real.exp (s * ⟪Z x,Z y⟫_ℝ) ∂μ ∂μ) ≤
      Real.exp (s^2 * LinearMap.trace ℝ (EuclideanSpace ℝ I) (K.comp K)) := by
  obtain ⟨A,hA,he⟩ := exists_symmetric_root h hp
  have hc (i : I) : Continuous (fun x => A (Z x) i) :=
    (EuclideanSpace.proj i).continuous.comp (A.continuous_of_finiteDimensional.comp hZ)
  have ht : 2 * (s^2 / 2) * L^2 ≤ 1/2 := by rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hb := Quenched.integral_exp_square_le μ hc (square_symmetric h) (square_positive h)
    (square_bound h hp hu) (mgf_root_le hA he hm) (by positivity : 0 ≤ s^2 / 2) ht
  refine (replica_le_quadratic μ hZ hA he hm s).trans (hb.trans_eq ?_)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem integrable_replica_exp (hZ : Continuous Z) (s : ℝ) :
    Integrable (fun p : Ω × Ω => Real.exp (s * ⟪Z p.1,Z p.2⟫_ℝ)) (μ.prod μ) := by
  have hmeas : Measurable (fun p : Ω × Ω => Real.exp (s * ⟪Z p.1,Z p.2⟫_ℝ)) :=
    (((hZ.measurable.comp measurable_fst).inner (𝕜 := ℝ)
      (hZ.measurable.comp measurable_snd)).const_mul s).exp
  have hc (x : Ω) : Continuous (fun y => Real.exp (s * ⟪Z x,Z y⟫_ℝ)) :=
    (((continuous_const (y := Z x)).inner (𝕜 := ℝ) hZ).const_mul s).rexp
  have hi (x : Ω) : Integrable (fun y => Real.exp (s * ⟪Z x,Z y⟫_ℝ)) μ :=
    (hc x).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr ⟨ae_of_all _ hi,?_⟩
  simp only [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact integrable_replica μ hZ s

theorem replica_prod_exp_le (hZ : Continuous Z) (h : K.IsSymmetric)
    (hp : ∀ v, 0 ≤ ⟪v,K v⟫_ℝ) (hu : ∀ v, ⟪v,K v⟫_ℝ ≤ L * ‖v‖^2)
    (hm : ∀ v, (∫ x, Real.exp ⟪v,Z x⟫_ℝ ∂μ) ≤ Real.exp (⟪v,K v⟫_ℝ / 2))
    (s : ℝ) (hs : s^2 * L^2 ≤ 1/2) :
    (∫ p : Ω × Ω, Real.exp (s * ⟪Z p.1,Z p.2⟫_ℝ) ∂μ.prod μ) ≤
      Real.exp (s^2 * LinearMap.trace ℝ (EuclideanSpace ℝ I) (K.comp K)) := by
  rw [integral_prod _ (integrable_replica_exp μ hZ s)]
  exact replica_exp_le μ hZ h hp hu hm s hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
