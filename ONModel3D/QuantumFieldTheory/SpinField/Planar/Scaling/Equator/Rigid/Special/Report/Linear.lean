module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Affine

/-! The centred affine response is a real linear map of the strain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report

open Stress Stress.Shear.Net Stress.Shear.Net.Law Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response.Root (Weight)

variable {I A : Type} [Fintype I] [MeasurableSpace A]
    {μ : FieldLaw 2} {D : A → Table I} {x : Point 2} {r c B M : ℝ}

private theorem layer_smul (T : Table I) (μ : FieldLaw 2) (M d : ℝ)
    (w : Weight I) (n : ℕ) (ω : Field 2) :
    T.layer μ M (d • w) n ω = d * T.layer μ M w n ω := by
  classical
  rw [Table.layer, Table.layer, mul_left_comm d]
  conv_rhs => arg 2; rw [Finset.mul_sum]
  refine congrArg ((n.factorial : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  split <;> simp [mul_assoc, Finset.mul_sum]

private theorem reading_smul {T : Table I} {w : Weight I} (d : ℝ)
    (hw : MemLp (T.rootRead μ M w) 2 μ.toMeasure) :
    reading μ T M (d • w) = d • reading μ T M w := by
  have he : lift μ (T.rootRead μ M (d • w)) = d • lift μ (T.rootRead μ M w) := by
    rw [lift_eq hw.coeFn_toLp]
    apply lift_eq
    filter_upwards [hw.coeFn_toLp,Lp.coeFn_smul d (hw.toLp _)] with ω hω hs
    rw [hs, Pi.smul_apply, hω, smul_eq_mul]
    simp only [Table.rootRead, layer_smul, mul_add]
  simp only [reading, center, he, real_inner_smul_right, smul_sub, smul_smul]

theorem affine_smul (h : Design μ D x r c B M) (hm : RegularLaw μ)
    (P : Measure A) [IsProbabilityMeasure P] (t d : ℝ) (H : Tensor) :
    affinePlan μ P D M t (d • H) = d • affinePlan μ P D M t H := by
  have he : affine D (d • H) = d • affine D H := by
    funext a n i b
    exact Chain.weight_smul _ _ _ _ _
  obtain ⟨_,hu⟩ := h.affine_plan H
  have hr (a) : reading μ (D a) M ((d • affine D H) a) =
      d • reading μ (D a) M (affine D H a) :=
    reading_smul d (hu.realizes hm a).memLp
  unfold affinePlan plan
  simp_rw [he, hr]
  rw [integral_smul, smul_comm t d]

def strain (h : Design μ D x r c B M) (hm : RegularLaw μ)
    (P : Measure A) [IsProbabilityMeasure P] (t : ℝ) : Tensor →ₗ[ℝ] Space μ where
  toFun := affinePlan μ P D M t
  map_add' := h.affine_add hm P t
  map_smul' := affine_smul h hm P t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report
end
