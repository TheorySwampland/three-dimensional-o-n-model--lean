module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Covariance.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Line

/-! # Internal orthogonal covariance of two blocks of smeared spin observables -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open FirstZero.Ball (RealWord)
open scoped Topology InnerProductSpace

variable {m n : ℕ} (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2)
    {μ : FieldLaw 2} {M : MomentFamily 2}

theorem product_push_append (ω : Field 2) (i : Fin m → Fin 2) (j : Fin n → Fin 2)
    (f : Fin (m+n) → RealTest) :
    product (ω.comp (push U)) (Fin.append i j) f =
      ∑ i' : Fin m → Fin 2, ∑ j' : Fin n → Fin 2,
        coefficient U i i' * coefficient U j j' * product ω (Fin.append i' j') f := by
  rw [product_append,product_push,product_push,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [product_append]
  ac_rfl

theorem product_invariant (ho : OrthogonalLaw μ) (i : Fin m → Fin 2) (f : Fin m → RealTest) :
    RealWord μ i f = ∫ ω, product (ω.comp (push U)) i f ∂μ.toMeasure := by
  have hR : Continuous (fun ω : Field 2 => ω.comp (push U)) :=
    ((push U).precomp ℝ).continuous
  have hmap : μ.map (fun ω => ω.comp (push U)) = μ := ho U
  have hc : Continuous (fun ω : Field 2 => product ω i f) :=
    continuous_finsetProd _ fun _ _ => continuous_eval_const _
  change (∫ ω, product ω i f ∂μ.toMeasure) = _
  conv_lhs => rw [← hmap,ProbabilityMeasure.toMeasure_map,
    integral_map hR.measurable.aemeasurable hc.aestronglyMeasurable]

theorem word_covariant (ho : OrthogonalLaw μ) (hm : RepresentsMoments μ M)
    (i : Fin m → Fin 2) (j : Fin n → Fin 2) (f : Fin (m+n) → RealTest) :
    RealWord μ (Fin.append i j) f =
      ∑ i' : Fin m → Fin 2, ∑ j' : Fin n → Fin 2,
        coefficient U i i' * coefficient U j j' * RealWord μ (Fin.append i' j') f := by
  have hi (i' : Fin m → Fin 2) (j' : Fin n → Fin 2) :
      Integrable (fun ω => coefficient U i i' * coefficient U j j' *
        product ω (Fin.append i' j') f) μ.toMeasure :=
    (hm _ (Fin.append i' j') f).1.const_mul _
  rw [product_invariant U ho]
  simp_rw [product_push_append]
  rw [integral_finsetSum _ (fun i' _ => integrable_finsetSum _ fun j' _ => hi i' j')]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [integral_finsetSum _ (fun j' _ => hi i' j')]
  simp only [integral_const_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin
end
