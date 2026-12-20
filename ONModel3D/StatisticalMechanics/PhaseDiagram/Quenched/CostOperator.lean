module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Frequency
public import Mathlib.Analysis.InnerProductSpace.Trace

/-! The periodic Fourier quadratic form in continuity/quenched.md, lines 65–75.
Each complex Fourier coefficient is a real linear map. Its Gram operator gives
the squared modulus, and the coordinate basis gives the trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open StatMech.FrontierA
open scoped InnerProductSpace

variable {k : ℕ}

private def costMode (A : (DyadicTorus k → ℝ) →ₗ[ℝ] (DyadicTorus k → ℝ))
    (χ : Periodic.Frequency k) : EuclideanSpace ℝ (DyadicTorus k) →ₗ[ℝ] ℂ where
  toFun v := finiteTorusFourierCoeff (A v.ofLp) χ
  map_add' v w := by
    simp only [WithLp.ofLp_add, map_add, finiteTorusFourierCoeff, Pi.add_apply,
      Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [WithLp.ofLp_smul, map_smul, finiteTorusFourierCoeff, Pi.smul_apply,
      smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul,
      mul_assoc, Finset.mul_sum]

theorem exists_cost_operator (A : (DyadicTorus k → ℝ) →ₗ[ℝ] (DyadicTorus k → ℝ))
    (C : ℝ) :
    ∃ B : EuclideanSpace ℝ (DyadicTorus k) →ₗ[ℝ] EuclideanSpace ℝ (DyadicTorus k),
      B.IsSymmetric ∧
      (∀ v : DyadicTorus k → ℝ, ⟪WithLp.toLp 2 v, B (WithLp.toLp 2 v)⟫_ℝ =
        C * Infrared.frequencyCost (A v)) ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (DyadicTorus k)) B =
        ∑ i : DyadicTorus k, C * Infrared.frequencyCost (A (Pi.single i 1)) := by
  let B := ∑ χ ∈ (Finset.univ : Finset (Periodic.Frequency k)).erase 0,
    (C * ((isingTorusCharacterDispersion χ)⁻¹ / Fintype.card (DyadicTorus k))) •
      ((costMode A χ).adjoint ∘ₗ costMode A χ)
  have hB (v : DyadicTorus k → ℝ) :
      ⟪WithLp.toLp 2 v, B (WithLp.toLp 2 v)⟫_ℝ = C * Infrared.frequencyCost (A v) := by
    simp only [B, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, inner_sum,
      real_inner_smul_right, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
      Infrared.frequencyCost, Complex.normSq_eq_norm_sq, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    change _ * ‖finiteTorusFourierCoeff (A v) χ‖ ^ 2 = _
    simp only [div_eq_mul_inv]
    ring
  refine ⟨B, ?_, hB, ?_⟩
  · exact LinearMap.isSymmetric_sum _ fun χ _ =>
      LinearMap.IsSymmetric.smul (by simp) (costMode A χ).isSymmetric_adjoint_comp_self
  · rw [LinearMap.trace_eq_sum_inner B (EuclideanSpace.basisFun (DyadicTorus k) ℝ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.basisFun_apply]
    exact hB (Pi.single i 1)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
