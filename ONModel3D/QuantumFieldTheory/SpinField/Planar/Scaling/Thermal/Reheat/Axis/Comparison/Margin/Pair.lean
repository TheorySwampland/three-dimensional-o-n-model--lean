module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Comparison.Margin.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabIntegral
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Continuity

/-! Compact heated covariances can be read with overlapping thin time windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open Critical.Rotation (Plane)
open Equator.Rigid (line)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Margin (fieldLeg fieldLeg_inner slabTest slabTest_compact slabTime
  slab_integral_group)
open FirstZero.Ball (RealWord integrate)
open scoped ContDiff InnerProductSpace Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {M : MomentFamily 2} {η c C : ℝ} {f g : Plane → ℝ}
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ family S)

include hS hg hη hc hC hQ in
theorem fieldLeg_pair_kernel (hm : RepresentsMoments Q M) {F G : RealTest}
    (hF : HasCompactSupport ⇑F) (hG : HasCompactSupport ⇑G) :
    Integrable (fun x : Point 2 × Point 2 => Equator.Magnetic.kernel Q 2 ![0,0] ![x.1,x.2] * F x.1 * G x.2) ∧
    ⟪fieldLeg hm F,fieldLeg hm G⟫_ℂ =
      ((∫ x : Point 2 × Point 2, Equator.Magnetic.kernel Q 2 ![0,0] ![x.1,x.2] * F x.1 * G x.2 : ℝ) : ℂ) := by
  obtain ⟨b,a,z,h⟩ := hQ
  obtain ⟨hi,hrep⟩ := Integral.represent (n := 2) h hS hg hη hc hC ![0,0] (f := ![F,G])
    (by intro i; fin_cases i; exacts [hF,hG])
  let K (x : Config 2 2) := Equator.Magnetic.kernel Q 2 ![0,0] x * ∏ j, (![F,G] : Fin 2 → RealTest) j (x j)
  let e : Config 2 2 ≃ᵐ Point 2 × Point 2 := MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e := volume_preserving_finTwoArrow _
  have hc' (x : Point 2 × Point 2) :
      K (e.symm x) = Equator.Magnetic.kernel Q 2 ![0,0] ![x.1,x.2] * F x.1 * G x.2 := by
    change Equator.Magnetic.kernel Q 2 ![0,0] ![x.1,x.2] *
      (∏ j, (![F,G] : Fin 2 → RealTest) j (![x.1,x.2] j)) = _
    simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,mul_assoc]
  have hp : windowPair Q 0 F G = ∫ x, K x := by
    simpa only [RealWord,mixedMoment,Fin.prod_univ_two,Matrix.cons_val_zero,
      Matrix.cons_val_one,windowPair,integrate,K] using! hrep
  refine ⟨((he.symm e).integrable_comp_of_integrable hi).congr (.of_forall hc'),?_⟩
  rw [fieldLeg_inner, hp]
  apply congrArg Complex.ofReal
  rw [← (he.symm e).integral_comp e.symm.measurableEmbedding K]
  exact integral_congr_ae (.of_forall hc')

include hS hQ in
theorem planePair_translate (u v : ℝ) :
    (∫ z : Plane × Plane, Equator.Magnetic.kernel Q 2 ![0,0]
      ![Reading.event.symm (u,z.1),Reading.event.symm (v,z.2)] * f z.1 * g z.2) =
      Transfer.planePair Q f g (v-u) := by
  refine integral_congr_ae ?_
  filter_upwards [Transfer.plane_ae_ne] with z hz
  have he : (u,z.1) - (v,z.2) = (0,z.1) - (v-u,z.2) :=
    Prod.ext (by change u-v = 0-(v-u); ring) rfl
  have hr : Transfer.sliceRadius u v z = Transfer.sliceRadius 0 (v-u) z := by
    unfold Transfer.sliceRadius
    rw [← Reading.event.symm.map_sub,← Reading.event.symm.map_sub,he]
  change Transfer.sliceKernel Q u v z * f z.1 * g z.2 =
    Transfer.sliceKernel Q 0 (v-u) z * f z.1 * g z.2
  rw [show Transfer.sliceKernel Q u v z = line Q (Transfer.sliceRadius u v z) from
    radial hS hQ (Transfer.slice_separated u v hz),
    show Transfer.sliceKernel Q 0 (v-u) z = line Q (Transfer.sliceRadius 0 (v-u) z) from
    radial hS hQ (Transfer.slice_separated 0 (v-u) hz),hr]

include hS hg hη hc hC hQ in
theorem fieldLeg_slab_pair (hline : Strict (line Q) η) (hm : RepresentsMoments Q M)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg' : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (n m : ℕ) :
    ⟪fieldLeg hm (slabTest n hf hfc), fieldLeg hm (slabTest m hg' hgc)⟫_ℂ =
      ((∫ p : ℝ × ℝ, slabTime n p.1 * slabTime m p.2 *
        Transfer.planePair Q f g (p.2 - p.1) : ℝ) : ℂ) := by
  obtain ⟨hi,hpair⟩ := fieldLeg_pair_kernel hS hg hη hc hC hQ hm
    (slabTest_compact n hf hfc) (slabTest_compact m hg' hgc)
  obtain ⟨hj,hgrouped⟩ := slab_integral_group
    (fun x y => Equator.Magnetic.kernel Q 2 ![0,0] ![x,y]) hf hfc hg' hgc n m 0
    (by simpa only [Pi.single_zero,sub_zero] using hi)
  simp only [Pi.single_zero,sub_zero] at hgrouped hj
  rw [hpair,hgrouped]
  apply congrArg Complex.ofReal
  rw [Measure.volume_eq_prod] at hj
  rw [Measure.volume_eq_prod,integral_prod _ hj]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have hi' := planePair_integrable hS hg hη hc hC hQ hline hf.continuous hg'.continuous hfc hgc p.1 p.2
  change (∫ y : Plane × Plane, (slabTime n p.1 * slabTime m p.2) *
    (Equator.Magnetic.kernel Q 2 ![0,0] ![Reading.event.symm (p.1,y.1),Reading.event.symm (p.2,y.2)] *
      f y.1 * g y.2)) = slabTime n p.1 * slabTime m p.2 * Transfer.planePair Q f g (p.2-p.1)
  rw [integral_const_mul_of_integrable hi',planePair_translate hS hQ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
end
