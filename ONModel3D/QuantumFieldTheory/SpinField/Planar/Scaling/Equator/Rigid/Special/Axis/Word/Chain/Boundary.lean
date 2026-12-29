module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Chain.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Smearing.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Ordered.Uniform
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Two orders of taking the cutoff limit and the boundary value
agree on separated real spacetime tests. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical Critical.Interaction Filter MeasureTheory Complex Set
open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction QFTInfra.OsterwalderSchraderAxiom
open Critical.Rotation (Plane)
open Projection.Entire.Energy.Insertion
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {k : ℕ} {A ε : ℝ}
    {B : ℕ → Fin k → E →L[ℂ] E} {φ : (Fin k → Plane) → ℝ}
    {Q : FieldLaw 2} {l : Fin k → Fin 2} {F : ComplexConfig 2 k → ℂ}
    {χ : (Fin k → ℝ) → ℝ} {g : Config 2 k → ℝ}
    (ho : OnOrdered C Ω B Q l φ) (h : Clock C Ω) (hc : Controlled C B A)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hm : (∫ y, φ y) = 1)
    (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (he : ∀ u y, g (points u y) = χ u * φ y)

include ho h hc hφ hφc hm hχ hχc hg hgc he

theorem OnOrdered.integral_depth (hf : DifferentiableOn ℂ F (forwardTube 2 k))
    (hs : EqOn (fun y => F (wickRotate y)) (fun y => (Magnetic.kernel Q k l y : ℂ))
      (orderedPositiveTimeRegion 2 k)) (hε : 0 < ε) :
    Tendsto (fun n => Interior.reading (amplitude C Ω (B n)) (steps k) g 0 ε)
      atTop (𝓝 (∫ X, F (approach X (steps k) ε) * (g X : ℂ))) := by
  have hu := (Interior.slice hf (Ordered.forward k) hε).continuous
  rw [← Transfer.spatial_smear_integral hu hχ hφ hχc hφc hm he]
  simp only [Interior.reading,jet,pow_zero,one_mul]
  obtain ⟨R,hR⟩ := h.path_bound hc hε
  refine tendsto_integral_of_dominated_convergence (fun X => R * ‖g X‖)
    (fun n => ((h.continuous_ray (B n) hε.le).mul
      (continuous_ofReal.comp hg.continuous)).aestronglyMeasurable)
    ((hg.continuous.integrable_of_hasCompactSupport hgc).norm.const_mul _) ?_ ?_
  · refine fun n => .of_forall fun X => ?_
    have hb := hR n X _ (Ordered.domain_end _ hε)
    rw [Ordered.path_end] at hb
    simp only [norm_mul,norm_real]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  exact .of_forall fun X => (ho.depth h hc hφ hφc hf hs hε X).mul_const _

theorem OnOrdered.distribution {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    (hM : Reconstructs Q M W) {w : Test 2 k} (hw : ∀ X, w X = (g X : ℂ)) :
    Tendsto (fun n => ∫ u, realValue C Ω (B n) u * (χ u : ℂ)) atTop (𝓝 (W k l w)) := by
  obtain ⟨F,hF,_,hv,hW⟩ := hM.2.2.1 k l
  have hs := ConformalFieldTheory.Ward.ordered_slice (Projection.intrinsic hM).1 hF
    (fun u => (hW u).2)
  refine Transfer.ordered_reading_boundary_tendsto (fun n => h.amplitude_diff (B n))
    (h.tube_bound hc) hg hgc (fun n => h.real_integral (B n) hg.continuous hgc hm he)
    (fun _ ht => ho.integral_depth h hc hφ hφc hm hχ hχc hg hgc he hF hs ht) ?_
  exact (hv w _ (Ordered.forward k)).congr fun t =>
    integral_congr_ae (.of_forall fun X => by simp only [hw])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
