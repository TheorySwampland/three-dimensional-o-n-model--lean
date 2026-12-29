module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Wedge.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Dilation
import UniqueCFT.Field.Spectrum.Cone
import Mathlib.Tactic.Ring

/-! Wick continuation transfers longitudinal reflection to the full Wightman distributions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Wedge

open Critical Critical.Interaction Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.Foundation.Tube
open QFTInfra.OsterwalderSchraderAxiom QFTInfra.WickRotationReconstruction QFTInfra.WightmanAxiom
open UniqueCFT.GNS.Spectrum (square_eq)
open scoped Topology

private theorem spatial_future {x : Point 2} (hx : x ∈ openFutureCone 2) :
    spatial x ∈ openFutureCone 2 := by
  refine ⟨by simpa [spatial_apply] using hx.1,?_⟩
  simpa [square_eq,Fin.sum_univ_two,spatial_apply] using hx.2

private theorem spatial_forward {n : ℕ} {y : Config 2 n} (hy : ForwardDirection y) :
    ForwardDirection (spatialConfig n y) := by
  intro i
  have h := hy i
  simp only [spatialConfig_apply]
  split <;> rename_i hi
  · rw [ite_eq_left hi] at h
    simpa only [sub_zero] using spatial_future h
  · rw [ite_eq_right hi] at h
    rw [← map_sub]
    exact spatial_future h

private def complexSpatial {n : ℕ} (z : ComplexConfig 2 n) : ComplexConfig 2 n :=
  fun i j => if j = 1 then -z i j else z i j

private theorem spatial_tube {n : ℕ} {z : ComplexConfig 2 n} (hz : z ∈ forwardTube 2 n) :
    complexSpatial z ∈ forwardTube 2 n := by
  change ForwardDirection (fun i j => (complexSpatial z i j).im)
  have he : (fun i j => (complexSpatial z i j).im) =
      spatialConfig n (fun i j => (z i j).im) := by
    funext i j
    by_cases hj : j = 1 <;> simp [complexSpatial,spatialConfig_apply,spatial_apply,hj]
  rw [he]
  exact spatial_forward hz

private theorem spatial_wick {n : ℕ} (x : Config 2 n) :
    complexSpatial (wickRotate x) = wickRotate (spatialConfig n x) := by
  funext i j
  fin_cases j <;> simp [complexSpatial,wickRotate,spatialConfig_apply,spatial_apply]

private theorem spatial_ordered {n : ℕ} {x : Config 2 n}
    (hx : x ∈ orderedPositiveTimeRegion 2 n) :
    spatialConfig n x ∈ orderedPositiveTimeRegion 2 n := by
  intro i
  simpa only [spatialConfig_apply,spatial_apply,show (0:Fin 3) ≠ 1 by decide,ite_false]
    using hx i

private theorem spatial_approach {n : ℕ} (x y : Config 2 n) (ε : ℝ) :
    complexSpatial (approach x y ε) = approach (spatialConfig n x) (spatialConfig n y) ε := by
  funext i j
  by_cases hj : j = 1 <;> simp [complexSpatial,spatialConfig_apply,spatial_apply,approach,hj]
  ring

private theorem spatial_integral {n : ℕ} (f : Test 2 n) (G : Config 2 n → ℂ) :
    (∫ x, G (spatialConfig n x) * f x) = ∫ x, G x * spatialTensor f x := by
  rw [← (spatialConfig_preserving n).integral_comp (spatialConfig n).toHomeomorph.measurableEmbedding
    (fun x => G x * spatialTensor f x)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have htw : spatialConfig n (spatialConfig n x) = x := by
    funext i
    exact spatial_twice (x i)
  simp only [spatialTensor_apply,htw]

theorem spatial_wightman {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    (hM : Reconstructs Q M W) {n : ℕ} (l : Fin n → Fin 2) (f : Test 2 n) :
    W n l (spatialTensor f) = W n l f := by
  obtain ⟨F,hF,_,hb,hw⟩ := hM.2.2.1 n l
  let G := F ∘ (complexSpatial (n := n))
  have hC : Differentiable ℂ (complexSpatial (n := n)) := by
    apply differentiable_pi.mpr
    intro i
    apply differentiable_pi.mpr
    intro j
    by_cases hj : j = 1 <;> simp [complexSpatial,hj] <;> fun_prop
  have hG : DifferentiableOn ℂ G (forwardTube 2 n) :=
    hF.comp hC.differentiableOn (fun _ hz => spatial_tube hz)
  have hs := ConformalFieldTheory.Ward.ordered_slice (Equator.Projection.intrinsic hM).1 hF
    (fun t => (hw t).2)
  have he : ∀ z ∈ forwardTube 2 n, G z = F z := by
    rw [IsingI.forwardTube_eq] at hG hF ⊢
    refine forwardTube_eq_of_eq_on_wickRealSection _ _ hG hF fun x hx => ?_
    have hx' := mem_orderedPositiveTimeRegion_of_wickRotate_mem_forwardTube hx
    change F (complexSpatial (wickRotate x)) = F (wickRotate x)
    rw [spatial_wick]
    refine (hs (spatial_ordered hx')).trans (Eq.trans ?_ (hs hx').symm)
    exact congrArg Complex.ofReal (spatial_kernel hM l (UniqueCFT.Tube.ordered_injective hx'))
  obtain ⟨x,hx⟩ := UniqueCFT.Tube.ordered_nonempty n
  let η : Config 2 n := fun i j => (wickRotate x i j).im
  have hη : ForwardDirection η := IsingI.wickRotate_mem_forwardTube hx
  have ht : Tendsto (fun ε : ℝ => ∫ y : Config 2 n, G (approach y η ε) * f y)
      (𝓝[>] 0) (𝓝 (W n l (spatialTensor f))) := by
    refine (hb (spatialTensor f) _ (spatial_forward hη)).congr fun ε => ?_
    simp only [G,Function.comp_apply,spatial_approach]
    exact (spatial_integral f (fun y => F (approach y (spatialConfig n η) ε))).symm
  refine tendsto_nhds_unique_of_eventuallyEq ht (hb f η hη) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact integral_congr_ae (.of_forall fun y =>
    congrArg (· * f y) (he _ (IsingI.approach_mem_forwardTube hη hε y)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Wedge
end
