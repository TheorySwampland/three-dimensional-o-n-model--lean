module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Comparison.Margin.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Heat.Covariance
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.AtTopBot.Prod

/-! Shift two thin slabs together, then pass to a plane covariance
at their time separation. The times may coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

open Critical Filter MeasureTheory NonGaussian
open Critical.Rotation (Plane)
open NonGaussian.Pairing (axisKernel)
open Recovery.Plane.Embedding (pull)
open Equator.Rigid (line)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Probe (placed)
open Equator.Rigid.Special.Axis.Margin (fieldLeg fieldLeg_inner fieldLeg_pull_move
  slabTest slabTime slabTest_compact slab_integral_group)
open scoped ContDiff Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c A : ℝ}
    (hS : IsRawField S) (hg : Growth η c A) (hη : 0 < η) (hc : 0 < c)
    (hA : 0 < A) (hQ : Q ∈ family S) (hline : Strict (line Q) η)
variable {M : MomentFamily 2} {f g ψ : Plane → ℝ}

theorem fieldLeg_timeShift (hS : IsRawField S) (hQ : Q ∈ family S)
    (hm : RepresentsMoments Q M) (G : RealTest) (s : ℝ) :
    pull (stationary hS hQ (Pi.single 0 s)) (fieldLeg hm G) =
      fieldLeg hm (G.compSubConstCLM ℝ (Pi.single 0 s)) :=
  fieldLeg_pull_move hm (stationary hS hQ (Pi.single 0 s)) G

include hS hQ in
private theorem placed_pair (hm : RepresentsMoments Q M) (F : RealTest) (s t : ℝ) :
    (windowPair Q 0 (placed F s) (placed F t) : ℂ) =
      ⟪fieldLeg hm F,pull (stationary hS hQ (Pi.single 0 (t-s))) (fieldLeg hm F)⟫_ℂ := by
  have he : placed F t = placed (placed F (t-s)) s := by
    apply SchwartzMap.ext
    intro x
    simp only [placed,SchwartzMap.compSubConstCLM_apply,sub_sub,← Pi.single_add,
      add_sub_cancel]
  rw [← fieldLeg_inner hm,he]
  unfold placed
  rw [← fieldLeg_timeShift hS hQ,← fieldLeg_timeShift hS hQ hm _ s,
    LinearIsometry.inner_map_map,fieldLeg_timeShift hS hQ hm F (t-s)]

include hS hg hη hc hA hQ hline

private theorem fieldLeg_slab_timeShift_pair (hm : RepresentsMoments Q M)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hgs : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (s : ℝ) (n m : ℕ) :
    ⟪fieldLeg hm (slabTest n hf hfc),
      pull (stationary hS hQ (Pi.single 0 s)) (fieldLeg hm (slabTest m hgs hgc))⟫_ℂ =
      ((∫ p : ℝ × ℝ, slabTime n p.1 * slabTime m p.2 *
        Transfer.planePair Q f g (s + p.2 - p.1) ∂volume : ℝ) : ℂ) := by
  rw [fieldLeg_timeShift hS hQ hm]
  have hshift : HasCompactSupport ⇑((slabTest m hgs hgc).compSubConstCLM ℝ (Pi.single 0 s)) :=
    (slabTest_compact m hgs hgc).comp_homeomorph (Homeomorph.subRight (Pi.single 0 s))
  obtain ⟨hi,hpair⟩ := Reheat.Axis.fieldLeg_pair_kernel hS hg hη hc hA hQ hm
    (slabTest_compact n hf hfc) hshift
  simp only [SchwartzMap.compSubConstCLM_apply] at hi hpair
  obtain ⟨hj,hgrouped⟩ := slab_integral_group
    (fun x y => Equator.Magnetic.kernel Q 2 ![0,0] ![x,y]) hf hfc hgs hgc n m s hi
  rw [hpair, hgrouped]
  apply congrArg Complex.ofReal
  let A (p : ℝ × ℝ) :=
    slabTime n p.1 * slabTime m (p.2 - s) * Transfer.planePair Q f g (p.2 - p.1)
  refine Eq.trans (b := ∫ p, A p) ?_ ?_
  · rw [Measure.volume_eq_prod] at hj
    rw [Measure.volume_eq_prod, integral_prod _ hj]
    refine integral_congr_ae (.of_forall fun p => ?_)
    dsimp only [A]
    have hi' := Reheat.Axis.planePair_integrable hS hg hη hc hA hQ hline
      hf.continuous hgs.continuous hfc hgc p.1 p.2
    rw [integral_const_mul_of_integrable hi', Reheat.Axis.planePair_translate hS hQ]
  · let : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant := by
      rw [Measure.volume_eq_prod]
      infer_instance
    rw [← integral_add_right_eq_self A (0,s)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [A, Prod.fst_add, Prod.snd_add, add_zero, add_sub_cancel_right]
    rw [add_comm p.2 s]

theorem slab_cov (hm : RepresentsMoments Q M)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {k : ℕ} (t : Fin k → ℝ) (i j : Fin k) :
    Tendsto (fun m => axisKernel Q (fun r => placed (slabTest m hψ hψc) (t r)) i j)
      atTop (𝓝 (Transfer.planePair Q ψ ψ (t j - t i))) := by
  have ht := (Reheat.Axis.planePair_slab_limit hS hg hη hc hA hQ hline
    hψ.continuous hψ.continuous hψc hψc (t j - t i)).comp tendsto_atTop_diagonal
  refine ht.congr fun m => ?_
  apply Complex.ofReal_injective
  exact (fieldLeg_slab_timeShift_pair hS hg hη hc hA hQ hline hm hψ hψc hψ hψc
    (t j - t i) m m).symm.trans (placed_pair hS hQ hm _ (t i) (t j)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
