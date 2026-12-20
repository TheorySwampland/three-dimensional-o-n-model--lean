module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Cost
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.State
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.SquareBound

/-! The entropy cost of a quadratic test under the actual marked law.
This is the last step of continuity/quenched.md, lines 66–75, with
the trace per site and the admissible Laplace parameter explicit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Quenched

namespace Perturbation

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]
  (P : Perturbation N) (β : ℝ) (π : Site →+ T) {s x C t L : ℝ}
  {F : PeriodicConfig N T → ℝ} {B : EuclideanSpace ℝ T →ₗ[ℝ] EuclideanSpace ℝ T}

theorem integral_square_mixture_le (hs : Valid s P.c)
    (hlin : ∀ v, |P.linear x v| ≤ C) (hmark : ∀ j v, |P.mark j v| ≤ C)
    (hf : Continuous F)
    (h : B.IsSymmetric) (hp : ∀ y, 0 ≤ ⟪y, B y⟫_ℝ)
    (hu : ∀ y, ⟪y, B y⟫_ℝ ≤ L * ‖y‖ ^ 2)
    (hm : ∀ v : T → ℝ,
      (∫ η, Real.exp (∑ i, v i * F (torusShift i η)) ∂(torusLaw N β π).toMeasure) ≤
        Real.exp (⟪WithLp.toLp 2 v, B (WithLp.toLp 2 v)⟫_ℝ / 2))
    (ht : 0 < t) (htL : 2 * t * L ≤ 1/2) :
    (∫ η, (F η)^2 ∂(P.mixture β π hs x).toMeasure) ≤
      2 * LinearMap.trace ℝ (EuclideanSpace ℝ T) B / Fintype.card T +
        2 * s * C * (1 + ∑ j, P.c j) / t := by
  let Z := fun (i : T) (η : PeriodicConfig N T) => F (torusShift i η)
  let Y := fun η => t * ∑ i, (Z i η)^2
  have hz (i : T) : Continuous (Z i) := hf.comp (continuous_torusShift N i)
  have hy : Continuous Y :=
    (continuous_finsetSum _ fun i _ => (hz i).pow 2).const_mul t
  have hb : Length.logTilt (torusLaw N β π).toMeasure Y ≤
      2 * t * LinearMap.trace ℝ (EuclideanSpace ℝ T) B :=
    (Real.log_le_iff_le_exp (integral_exp_pos
      (hy.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)))).mpr
      (integral_exp_square_le _ hz h hp hu hm ht.le htL)
  have hc := P.sum_mass_integral_le_logTilt β π hs.nonneg hs.total hlin hmark hy
  rw [← P.integral_mixture β π hs x hy] at hc
  have he : (∫ η, Y η ∂(P.mixture β π hs x).toMeasure) =
      t * (Fintype.card T : ℝ) * ∫ η, (F η)^2 ∂(P.mixture β π hs x).toMeasure := by
    unfold Y
    rw [integral_const_mul,integral_finsetSum _ (f := fun i η => (Z i η)^2) (fun i _ =>
      ((hz i).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))]
    simp only [Z,(P.stationary_mixture β π hs x).integral_shift _
      (F := fun η => (F η)^2) (hf.pow 2),
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
  have hn : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ (mul_pos ht hn)).mp
  rw [← he]
  refine (hc.trans (add_le_add_left hb _)).trans_eq ?_
  field_simp

end Perturbation

end Quenched

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
