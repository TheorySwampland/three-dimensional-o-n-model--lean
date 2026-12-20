module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Linearize
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.GaussianSquare
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Spectrum
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.NormalRotation

/-! The trace estimate of continuity/quenched.md, lines 65–75.
Independence is used only for the auxiliary Gaussian coordinates.
The field itself satisfies a joint linear exponential moment bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Quenched

variable {I : Type*} [Fintype I] {L t : ℝ}
  {B : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I}

theorem gaussian_quadratic (h : B.IsSymmetric) (hp : ∀ x, 0 ≤ ⟪x, B x⟫_ℝ)
    (hu : ∀ x, ⟪x, B x⟫_ℝ ≤ L * ‖x‖ ^ 2) (ht : 0 ≤ t) (hs : 2 * t * L ≤ 1/2) :
    Integrable (fun g : I → ℝ =>
      Real.exp (t * ⟪WithLp.toLp 2 g, B (WithLp.toLp 2 g)⟫_ℝ)) (gamma I) ∧
    (∫ g : I → ℝ, Real.exp (t * ⟪WithLp.toLp 2 g, B (WithLp.toLp 2 g)⟫_ℝ) ∂gamma I) ≤
      Real.exp (2 * t * LinearMap.trace ℝ (EuclideanSpace ℝ I) B) := by
  obtain ⟨U,b,hb,htr,he⟩ := exists_spectrum h hp hu
  let F (z : I → ℝ) := Real.exp (t * ∑ i, b i * (z i)^2)
  obtain ⟨hi,hl⟩ := gaussian_square_pi b ht (fun i => (hb i).1)
    (fun i => (mul_le_mul_of_nonneg_left (hb i).2 (by positivity : 0 ≤ 2*t)).trans hs)
  simp_rw [he, ← htr]
  exact ⟨(integrable_normalRotation_iff U F).mpr hi,
    (integral_normalRotation U F).trans_le hl⟩

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {Z : I → Ω → ℝ}

theorem integral_exp_square_le (hZ : ∀ i, Continuous (Z i))
    (h : B.IsSymmetric) (hp : ∀ x, 0 ≤ ⟪x, B x⟫_ℝ)
    (hu : ∀ x, ⟪x, B x⟫_ℝ ≤ L * ‖x‖ ^ 2)
    (hm : ∀ v : I → ℝ, (∫ x, Real.exp (∑ i, v i * Z i x) ∂μ) ≤
      Real.exp (⟪WithLp.toLp 2 v, B (WithLp.toLp 2 v)⟫_ℝ / 2))
    (ht : 0 ≤ t) (hs : 2 * t * L ≤ 1/2) :
    (∫ x, Real.exp (t * ∑ i, (Z i x)^2) ∂μ) ≤
      Real.exp (2 * t * LinearMap.trace ℝ (EuclideanSpace ℝ I) B) := by
  obtain ⟨hi,hb⟩ := gaussian_quadratic h hp hu ht hs
  rw [integral_linearize_average μ ht hZ]
  refine (integral_mono (integrable_linearize_average μ ht hZ) hi ?_).trans hb
  intro g
  have hg := hm (Real.sqrt (2*t) • g)
  simp only [WithLp.toLp_smul,map_smul,real_inner_smul_left,real_inner_smul_right,
    Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum] at hg
  refine hg.trans_eq (congrArg Real.exp ?_)
  rw [← mul_assoc,← sq,Real.sq_sqrt (by positivity)]
  ring

end Quenched

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
