module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Design
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Transport

/-! The affine response is an additive function of the strain. The
same colour identity holds for every family of geometric coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open Critical.Interaction (OrthogonalLaw)

variable {I A : Type} [Fintype I] [MeasurableSpace A]
    {μ : FieldLaw 2} {D : A → Table I} {x : Point 2} {r c B M L : ℝ}
    {w : A → Weight I}

theorem ValidPlan.color (h : ValidPlan μ D x r c B M L w) (hm : RegularLaw μ)
    (ho : OrthogonalLaw μ) (hc : ∀ a, (D a).Colored)
    (P : Measure A) [IsProbabilityMeasure P] (t : ℝ) (f g : RealTest) :
    ⟪plan μ P D M t w,probe hm.products f g 0⟫_ℝ =
      ⟪plan μ P D M t w,probe hm.products f g 1⟫_ℝ := by
  have ht : MeasurePreserving (MeasurableEquiv.refl A) P P := MeasurePreserving.id P
  conv_rhs => rw [← one_mul ⟪_,_⟫_ℝ]
  refine h.transform h hm ht (exchange_preserving ho) ?_ (exchange_probe hm.products ho f g) t
  exact Eventually.of_forall fun a ω => ((hc a).rootRead ho M (w a) ω).trans (one_mul _).symm

def affinePlan (μ : FieldLaw 2) (P : Measure A) (D : A → Table I) (M t : ℝ) (H : Tensor) :=
  plan μ P D M t (affine D H)

theorem Design.affine_add (h : Design μ D x r c B M) (hm : RegularLaw μ)
    (P : Measure A) [IsProbabilityMeasure P] (t : ℝ) (H G : Tensor) :
    affinePlan μ P D M t (H+G) = affinePlan μ P D M t H + affinePlan μ P D M t G := by
  have he : affine D (H+G) = affine D H + affine D G := by
    funext a n i b
    exact Chain.weight_add _ _ _ _ _
  obtain ⟨_,hu⟩ := h.affine_plan H
  obtain ⟨_,hv⟩ := h.affine_plan G
  unfold affinePlan
  rw [he,hu.add hv hm P]

def Design.affineHom (h : Design μ D x r c B M) (hm : RegularLaw μ)
    (P : Measure A) [IsProbabilityMeasure P] (t : ℝ) : Tensor →+ Space μ where
  toFun := affinePlan μ P D M t
  map_add' := h.affine_add hm P t
  map_zero' := by
    have he := h.affine_add hm P t 0 0
    rw [add_zero] at he
    exact (add_left_cancel (he.symm.trans (add_zero _).symm))

theorem Design.affine_sum (h : Design μ D x r c B M) (hm : RegularLaw μ)
    (P : Measure A) [IsProbabilityMeasure P] (t : ℝ) (ψ : RealTest) :
    (∑ i : Fin 4, affinePlan μ P D M t
      (Positive.rotate (Equiv.swap 1 3 i) (Stress.strain (Response.velocity ψ) x))) = 0 := by
  let F := h.affineHom hm P t
  change (∑ i : Fin 4, F (Positive.rotate (Equiv.swap 1 3 i)
    (Stress.strain (Response.velocity ψ) x))) = 0
  rw [Equiv.sum_comp (Equiv.swap (1 : Fin 4) 3)
    (fun i => F (Positive.rotate i (Stress.strain (Response.velocity ψ) x))),
    ← map_sum,Positive.rotate_strain,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
