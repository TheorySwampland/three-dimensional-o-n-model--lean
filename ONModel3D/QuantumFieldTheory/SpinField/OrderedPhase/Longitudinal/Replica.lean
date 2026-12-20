module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-! The two linear exponential bounds in longitudinal-zero/sparse.md,
lines 46–60. Integrating out the second copy leaves the squared norm of
the transformed first copy. Its linear bound has covariance operator K². -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open MeasureTheory
open scoped InnerProductSpace

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
  {Z : Ω → EuclideanSpace ℝ I}
  {A K : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I}

theorem mgf_root_le {μ : Measure Ω} (hA : A.IsSymmetric) (he : A.comp A = K)
    (hm : ∀ v : EuclideanSpace ℝ I, (∫ x, Real.exp ⟪v,Z x⟫_ℝ ∂μ) ≤
      Real.exp (⟪v,K v⟫_ℝ / 2)) (v : I → ℝ) :
    (∫ x, Real.exp (∑ i, v i * A (Z x) i) ∂μ) ≤
      Real.exp (⟪WithLp.toLp 2 v,(K.comp K) (WithLp.toLp 2 v)⟫_ℝ / 2) := by
  let w : EuclideanSpace ℝ I := WithLp.toLp 2 v
  have hsum (x : Ω) : (∑ i, v i * A (Z x) i) = ⟪A w,Z x⟫_ℝ := by
    rw [hA w, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  simp_rw [hsum]
  refine (hm (A w)).trans_eq ?_
  rw [hA w, ← he]
  rfl

variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
  (μ : Measure Ω) [IsFiniteMeasure μ]

theorem integrable_replica (hZ : Continuous Z) (s : ℝ) :
    Integrable (fun x => ∫ y, Real.exp (s * ⟪Z x,Z y⟫_ℝ) ∂μ) μ := by
  have h : Continuous (fun v : EuclideanSpace ℝ I => ∫ y, Real.exp (s * ⟪v,Z y⟫_ℝ) ∂μ) := by
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := μ) (f := fun (v : EuclideanSpace ℝ I) y => Real.exp (s * ⟪v,Z y⟫_ℝ))
      ((continuous_fst.inner (𝕜 := ℝ) (hZ.comp continuous_snd)).const_mul s).rexp
      isCompact_univ
  exact (h.comp hZ).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem replica_le_quadratic (hZ : Continuous Z) (hA : A.IsSymmetric) (he : A.comp A = K)
    (hm : ∀ v : EuclideanSpace ℝ I, (∫ x, Real.exp ⟪v,Z x⟫_ℝ ∂μ) ≤
      Real.exp (⟪v,K v⟫_ℝ / 2)) (s : ℝ) :
    (∫ x, ∫ y, Real.exp (s * ⟪Z x,Z y⟫_ℝ) ∂μ ∂μ) ≤
      ∫ x, Real.exp (s^2 / 2 * ∑ i, (A (Z x) i)^2) ∂μ := by
  have hc : Continuous (fun x => Real.exp (s^2 / 2 * ∑ i, (A (Z x) i)^2)) := by
    simp_rw [← EuclideanSpace.real_norm_sq_eq]
    exact (((A.continuous_of_finiteDimensional.comp hZ).norm.pow 2).const_mul _).rexp
  refine integral_mono (integrable_replica μ hZ s)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) fun x => ?_
  have hx := hm (s • Z x)
  simp only [real_inner_smul_left, map_smul, real_inner_smul_right] at hx
  refine hx.trans_eq (congrArg Real.exp ?_)
  rw [← he, LinearMap.comp_apply, ← hA, real_inner_self_eq_norm_sq,
    EuclideanSpace.real_norm_sq_eq]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
