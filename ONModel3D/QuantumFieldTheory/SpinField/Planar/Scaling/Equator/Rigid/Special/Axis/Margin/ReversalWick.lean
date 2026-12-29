module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Rigidity
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.HalfInput
import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Dilation
import UniqueCFT.Field.Spectrum.Cone
import NonzeroQFT.HankelMirrorVolume
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Tactic.Ring

/-! Pure time reversal of a Wick kernel fixes its real Euclidean section. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical Critical.Interaction Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.Foundation.Tube
open QFTInfra.WickRotationReconstruction QFTInfra.WightmanAxiom
open UniqueCFT.GNS.Spectrum (square_eq)
open Critical.Reconstruction (timeMirror timeMirror_apply timeMirror_involutive)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open scoped ComplexConjugate Topology

private def timeImag : Point 2 →L[ℝ] Point 2 := -timeMirror.toContinuousLinearMap

private theorem timeImag_apply (x : Point 2) (j : Fin 3) :
    timeImag x j = if j = 0 then x j else -x j := by
  by_cases hj : j = 0 <;>
    simp [timeImag,timeMirror_apply,QFTInfra.OsterwalderSchraderAxiom.timeReflection,hj]

private theorem time_future {x : Point 2} (hx : x ∈ openFutureCone 2) :
    timeImag x ∈ openFutureCone 2 := by
  refine ⟨by simpa [timeImag_apply] using hx.1,?_⟩
  simpa [square_eq,Fin.sum_univ_two,timeImag_apply] using hx.2

private theorem time_forward {n : ℕ} {y : Config 2 n} (hy : ForwardDirection y) :
    ForwardDirection (fun i => timeImag (y i)) := by
  intro i
  have h := hy i
  dsimp only at h ⊢
  split <;> rename_i hi
  · rw [ite_eq_left hi] at h
    simpa only [sub_zero] using time_future h
  · rw [ite_eq_right hi] at h
    rw [← map_sub]
    exact time_future h

private def complexTime {n : ℕ} (z : ComplexConfig 2 n) : ComplexConfig 2 n :=
  fun i j => if j = 0 then -z i j else z i j

private theorem time_tube {n : ℕ} {z : ComplexConfig 2 n} (hz : z ∈ forwardTube 2 n) :
    complexTime (star z) ∈ forwardTube 2 n := by
  change ForwardDirection (fun i j => (complexTime (star z) i j).im)
  have he : (fun i j => (complexTime (star z) i j).im) =
      (fun i => timeImag (fun j => (z i j).im)) := by
    funext i j
    by_cases hj : j = 0 <;> simp [complexTime,timeImag_apply,hj]
  rw [he]
  exact time_forward hz

private theorem time_wick {n : ℕ} (x : Config 2 n) :
    complexTime (star (wickRotate x)) = wickRotate x := by
  funext i j
  by_cases hj : j = 0 <;> simp [complexTime,wickRotate,hj]

private def timeConfig (n : ℕ) : Config 2 n ≃L[ℝ] Config 2 n :=
  ContinuousLinearEquiv.piCongrRight fun _ => timeMirror

private theorem timeConfig_apply {n : ℕ} (x : Config 2 n) (i : Fin n) :
    timeConfig n x i = timeMirror (x i) := by rfl

private theorem time_approach {n : ℕ} (x y : Config 2 n) (ε : ℝ) :
    complexTime (star (approach x y ε)) =
      approach (timeConfig n x) (fun i => timeImag (y i)) ε := by
  funext i j
  by_cases hj : j = 0 <;>
    simp [complexTime,timeConfig_apply,timeImag_apply,timeMirror_apply,
      QFTInfra.OsterwalderSchraderAxiom.timeReflection,approach,hj]
  ring

private theorem time_integral {n : ℕ} (f : Test 2 n) (G : Config 2 n → ℂ) :
    (∫ x, conj (G (timeConfig n x)) * f x) =
      conj (∫ x, G x * Critical.Reconstruction.reflect timeMirror f x) := by
  have hp : MeasurePreserving (timeConfig n) volume volume :=
    volume_preserving_pi fun _ => (coordinateFieldMirror 0).measurePreserving_reflect
  rw [← hp.integral_comp (timeConfig n).toHomeomorph.measurableEmbedding
    (fun x => G x * Critical.Reconstruction.reflect timeMirror f x), ← integral_conj]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have htw (i : Fin n) : timeMirror (timeMirror (x i)) = x i := timeMirror_involutive _
  simp only [Critical.Reconstruction.reflect_apply,timeConfig_apply,htw,map_mul,
    starRingEnd_self_apply]

theorem wightman_time_reflect {Q : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} (hM : Reconstructs Q M W)
    {n : ℕ} (l : Fin n → Fin 2) (f : Test 2 n) :
    W n l (Critical.Reconstruction.reflect timeMirror f) = conj (W n l f) := by
  obtain ⟨F,hF,_,hb,hw⟩ := hM.2.2.1 n l
  let G (z : ComplexConfig 2 n) := conj (F (complexTime (star z)))
  have hC : Differentiable ℂ (complexTime (n := n)) := by
    apply differentiable_pi.mpr
    intro i
    apply differentiable_pi.mpr
    intro j
    by_cases hj : j = 0 <;> simp [complexTime,hj] <;> fun_prop
  have hG : DifferentiableOn ℂ G (forwardTube 2 n) := by
    intro z hz
    have hd : DifferentiableAt ℂ (F ∘ complexTime) (star z) :=
      (hF.differentiableAt ((UniqueCFT.Tube.isOpen_tube n).mem_nhds (time_tube hz))).comp _
        (hC _)
    have hh := hd.star_star
    rw [star_star] at hh
    exact hh.differentiableWithinAt
  have hs := ConformalFieldTheory.Ward.ordered_slice (Projection.intrinsic hM).1 hF
    (fun t => (hw t).2)
  have he : ∀ z ∈ forwardTube 2 n, G z = F z := by
    rw [IsingI.forwardTube_eq] at hG hF ⊢
    refine forwardTube_eq_of_eq_on_wickRealSection _ _ hG hF fun x hx => ?_
    have hr := hs (mem_orderedPositiveTimeRegion_of_wickRotate_mem_forwardTube hx)
    change G (wickRotate x) = F (wickRotate x)
    simp only [G,time_wick,hr,Complex.conj_ofReal]
  obtain ⟨x,hx⟩ := UniqueCFT.Tube.ordered_nonempty n
  let η : Config 2 n := fun i j => (wickRotate x i j).im
  have hη : ForwardDirection η := IsingI.wickRotate_mem_forwardTube hx
  have hl := (Complex.continuous_conj.tendsto _).comp
    (hb (Critical.Reconstruction.reflect timeMirror f) _ (time_forward hη))
  have ht : Tendsto (fun ε : ℝ => ∫ y : Config 2 n, G (approach y η ε) * f y)
      (𝓝[>] 0) (𝓝 (conj (W n l (Critical.Reconstruction.reflect timeMirror f)))) := by
    refine hl.congr fun ε => ?_
    simp only [Function.comp_apply,G,time_approach]
    exact (time_integral f (fun y => F (approach y (fun i => timeImag (η i)) ε))).symm
  have hc := tendsto_nhds_unique_of_eventuallyEq ht (hb f η hη) (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact integral_congr_ae (.of_forall fun y =>
      congrArg (· * f y) (he _ (IsingI.approach_mem_forwardTube hη hε y))))
  rw [← hc,starRingEnd_self_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
