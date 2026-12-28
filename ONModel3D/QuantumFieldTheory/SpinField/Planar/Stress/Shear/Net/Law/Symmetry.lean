module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Covariance

/-! The three local Taylor orders have precisely the symmetries
used in the two-window magnetic detector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open Scaling.Transformation.Similarity
open Critical.Interaction (Reconstructs)
open QFTInfra.WightmanAxiom (JointDistribution)
open Matrix
open Critical.Interaction (OrthogonalLaw)
open scoped ContDiff

variable {I A : Type} [Fintype I] [MeasurableSpace A] {D : A → Table I}
    {μ : FieldLaw 2} {x : Point 2} {r c B M L : ℝ}
    {N : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {P : Measure A} [IsProbabilityMeasure P]

theorem Covariant.affine_symmetry (hc : Covariant P D x) (hd : Design μ D x r c B M)
    (hm : RegularLaw μ) (hw : Reconstructs μ N W) (ho : OrthogonalLaw μ)
    (t : ℝ) (f g ψ : RealTest) :
    Symmetry hm.products x f g 0
      (affinePlan μ P D M t (Stress.strain (Response.velocity ψ) x)) := by
  let H := Stress.strain (Response.velocity ψ) x
  obtain ⟨_,hv⟩ := hd.affine_plan H
  refine ⟨hv.color hm ho hd.colored P t f g,fun _ => ?_,fun he => False.elim ((show (0 : Fin 3) ≠ 1 by decide) he),fun _ => ?_,
    fun he => False.elim ((show (0 : Fin 3) ≠ 2 by decide) he)⟩
  · rw [hc.affine_pair hd hm hw]
    simp [Positive.rotate, Positive.turn, Equiv.swap_apply_def]
  · simp_rw [hc.affine_pair hd hm hw]
    rw [Finset.sum_add_distrib]
    rw [← sum_inner, hd.affine_sum hm P t ψ, inner_zero_left,add_zero]

theorem Covariant.quadratic_symmetry (hc : Covariant P D x) (hd : Design μ D x r c B M)
    (hm : RegularLaw μ) (hw : Reconstructs μ N W) (ho : OrthogonalLaw μ)
    {v : Point 2 → Point 2} (hv : ContDiff ℝ ∞ v) {h : ℝ}
    (ha : ValidPlan μ D x r c B M L (correction D (Response.Flux.quadratic v x) h x))
    (t : ℝ) (f g : RealTest) :
    Symmetry hm.products x f g 1
      (plan μ P D M t (correction D (Response.Flux.quadratic v x) h x)) := by
  refine ⟨ha.color hm ho hd.colored P t f g, ?_, fun _ => hc.quadratic_pair hm hw hv ha t f g,
    ?_, ?_⟩ <;> intro he <;> norm_num at he

theorem ValidPlan.remainder_symmetry {w : A → Weight I}
    (h : ValidPlan μ D x r c B M L w) (hm : RegularLaw μ) (ho : OrthogonalLaw μ)
    (hc : ∀ a, (D a).Colored) (P : Measure A) [IsProbabilityMeasure P] (t : ℝ)
    (f g : RealTest) :
    Symmetry hm.products x f g 2 (plan μ P D M t w) := by
  refine ⟨h.color hm ho hc P t f g,?_,?_,?_,fun _ => h.centered hm P t⟩ <;>
    intro he <;> norm_num at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
