module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabIntegralGeometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabPair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Continuity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! The shifted pairing of thin time windows is a time average of the plane-smeared covariance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Critical.Rotation (Plane)
open Recovery.Plane (stationary)
open Recovery.Plane.Embedding (pull)
open scoped ContDiff InnerProductSpace Topology

variable {Q : FieldLaw 2} {M : MomentFamily 2} {q : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {a : ℕ → Spacing} {z : Spacing → Spacing} {f g : Plane → ℝ}

theorem fieldLeg_slab_timeShift_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 Q))
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hm : RepresentsMoments Q M)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (s : ℝ) (n m : ℕ)
    (hq : 0 < q) (h2 : q < 2) (hy : 0 < line Q 1)
    (hmajor : ∀ r > (0 : ℝ), line Q r ≤ line Q 1 * r ^ (-q)) :
    ⟪fieldLeg hm (slabTest n hf hfc),
      pull (stationary hν hS ha hl (Pi.single 0 s)) (fieldLeg hm (slabTest m hg hgc))⟫_ℂ =
      ((∫ p : ℝ × ℝ, slabTime n p.1 * slabTime m p.2 *
        Transfer.planePair Q f g (s + p.2 - p.1) ∂volume : ℝ) : ℂ) := by
  obtain ⟨hi,hpair⟩ := fieldLeg_timeShift_pair hν hS ha hl hp hQ hm
    (slabTest n hf hfc) (slabTest m hg hgc) s
  obtain ⟨hj,hgrouped⟩ := slab_integral_group
    (fun x y => Magnetic.kernel Q 2 ![0,0] ![x,y]) hf hfc hg hgc n m s hi
  rw [hpair, hgrouped]
  apply congrArg Complex.ofReal
  let A (p : ℝ × ℝ) :=
    slabTime n p.1 * slabTime m (p.2 - s) * Transfer.planePair Q f g (p.2 - p.1)
  refine Eq.trans (b := ∫ p, A p) ?_ ?_
  · rw [Measure.volume_eq_prod] at hj
    rw [Measure.volume_eq_prod, integral_prod _ hj]
    refine integral_congr_ae (.of_forall fun p => ?_)
    dsimp only [A]
    have hi' := Transfer.planePair_integrable hν hS hp hQ hq h2 hy hmajor
      hf.continuous hg.continuous hfc hgc p.1 p.2
    rw [integral_const_mul_of_integrable hi', Transfer.planePair_translate hν hS hp hQ]
  · let : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant := by
      rw [Measure.volume_eq_prod]
      infer_instance
    rw [← integral_add_right_eq_self A (0,s)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [A, Prod.fst_add, Prod.snd_add, add_zero, add_sub_cancel_right]
    rw [add_comm p.2 s]

theorem fieldLeg_slab_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 Q))
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hm : RepresentsMoments Q M)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (n m : ℕ)
    (hq : 0 < q) (h2 : q < 2) (hy : 0 < line Q 1)
    (hmajor : ∀ r > (0 : ℝ), line Q r ≤ line Q 1 * r ^ (-q)) :
    ⟪fieldLeg hm (slabTest n hf hfc), fieldLeg hm (slabTest m hg hgc)⟫_ℂ =
      ((∫ p : ℝ × ℝ, slabTime n p.1 * slabTime m p.2 *
        Transfer.planePair Q f g (p.2 - p.1) ∂volume : ℝ) : ℂ) := by
  have htest : (slabTest m hg hgc).compSubConstCLM ℝ (Pi.single 0 (0 : ℝ)) = slabTest m hg hgc := by
    ext x
    simp only [SchwartzMap.compSubConstCLM_apply, Pi.single_zero, sub_zero]
  simpa only [fieldLeg_timeShift hν hS ha hl hm, htest, zero_add] using
    fieldLeg_slab_timeShift_pair hν hS ha hl hp hQ hm hf hfc hg hgc 0 n m hq h2 hy hmajor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
