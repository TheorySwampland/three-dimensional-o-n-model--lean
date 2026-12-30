module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Approach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Cluster
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith

/-! The strain of a divergence free stream in the future, paired with the limit
tensor, is orthogonal to all words of smeared fields. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Recovery.Plane (Realization future)
open Equator.Loop.Time
open Light.Plane (nested_le)
open Slice
open Stress StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net (Space)
open Stress.Fixed.Construction.Response (mesh)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity)
open Selection.Network.Eliminate.Origin.Cap.Traction (Moves work resting strain_continuous)
open scoped Topology Matrix ComplexInnerProductSpace

theorem timeFlip_volume : MeasurePreserving (fun x : Point 2 => timeFlip *ᵥ x) := by
  have h : MeasurePreserving (fun x : Point 2 => fun i : Fin 3 => (if i = 0 then Neg.neg else id) (x i)) :=
    volume_preserving_pi fun i => by
      split_ifs
      · exact Measure.measurePreserving_neg volume
      · exact MeasurePreserving.id _
  refine (show (fun x : Point 2 => timeFlip *ᵥ x) = _ from funext fun x => funext fun i => ?_) ▸ h
  fin_cases i <;> simp [timeFlip,Matrix.mulVec_diagonal]

private theorem component_support (i : Fin 2) (f : RealTest) :
    tsupport ⇑(componentTest (N := 2) i f) ⊆ tsupport ⇑f := by
  refine closure_mono fun x hx => ?_
  intro h
  exact hx ((componentTest_apply (N := 2) i f x).trans (by rw [h,zero_smul]))

/-- The word of smeared fields as a square-integrable functional. -/
theorem word_future {Q : FieldLaw 2} (hr : FirstZero.RegularLaw Q) {m : ℕ} (l : Fin m → Fin 2)
    {f : Fin m → RealTest} (hf : ∀ i, HasCompactSupport ⇑(f i)) (hs : ∀ i, tsupport ⇑(f i) ⊆ future) :
    ∃ X : Space Q, (⇑X =ᵐ[Q.toMeasure] fun ω => ∏ i, ω (componentTest (l i) (f i))) ∧
      complexify Q X ∈ Recovery.Plane.futureSpace Q := by
  have hm := Stress.Shear.Net.Law.memLp_product hr.products fun i => componentTest (N := 2) (l i) (f i)
  refine ⟨hm.toLp _,hm.coeFn_toLp,mem_lpMeas_iff_aestronglyMeasurable.mpr ?_⟩
  have h₁ : AEStronglyMeasurable[Recovery.Strong.Magnetic.info future]
      (fun ω => ∏ i, ω (componentTest (N := 2) (l i) (f i))) Q.toMeasure := by
    refine (Measurable.stronglyMeasurable (Finset.measurable_fun_prod _ fun i _ => ?_)).aestronglyMeasurable
    exact Recovery.Strong.Magnetic.evaluate
      ((hf i).of_isClosed_subset (isClosed_tsupport _) (component_support (l i) (f i)))
      ((component_support (l i) (f i)).trans (hs i))
  exact (Complex.continuous_ofReal.comp_aestronglyMeasurable (h₁.congr hm.coeFn_toLp.symm)).congr
    (complexify_ae _).symm

/-- The places where a potential lives. -/
@[expose] def places (P : Potential) : Set (Point 2) := ⋃ i, ⋃ j, tsupport ⇑(P i j)

theorem places_compact {P : Potential} (hP : ∀ i j, HasCompactSupport ⇑(P i j)) : IsCompact (places P) :=
  isCompact_iUnion fun i => isCompact_iUnion fun j => hP i j

theorem strain_places {P : Potential} (hP : ∀ i j, HasCompactSupport ⇑(P i j)) {x : Point 2}
    (hx : x ∉ places P) (i j : Fin 3) : strain (velocity P) x i j = 0 := by
  have hv (i : Fin 3) : ⇑(velocity P i) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(places_compact hP).isClosed.isOpen_compl.mem_nhds hx] with y hy
    have h (i j : Fin 3) : fderiv ℝ (P i j) y = 0 :=
      fderiv_of_notMem_tsupport ℝ fun h => hy (Set.mem_iUnion₂.mpr ⟨i,j,h⟩)
    rw [Selection.Observation.Estimate.Discrete.Common.Stokes.velocity_apply]
    simp only [h,zero_apply,sub_self,Finset.sum_const_zero]
  simp only [strain,Matrix.of_apply,(hv _).fderiv_eq,fderiv_fun_const,Pi.zero_apply,zero_apply,add_zero,
    zero_div]

/-- A positive lower bound for the time on a compact set in the future. -/
theorem exists_time {C : Set (Point 2)} (hC : IsCompact C) (hf : C ⊆ future) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ x ∈ C, τ < x 0 := by
  rcases C.eq_empty_or_nonempty with h | h
  · exact ⟨1,one_pos,le_rfl,by simp [h]⟩
  obtain ⟨x,hx,hm⟩ := hC.exists_isMinOn h (continuous_apply 0).continuousOn
  have hp : 0 < x 0 := hf hx
  refine ⟨min 1 (x 0/2),lt_min one_pos (half_pos hp),min_le_left _ _,fun y hy => ?_⟩
  have h₁ : x 0 ≤ y 0 := hm hy
  exact (min_le_right _ _).trans_lt (by linarith only [h₁,hp])

theorem reflected_places {P : Potential} {i j : Fin 3} {x : Point 2}
    (hx : x ∈ tsupport ⇑(reflected P i j)) : timeFlip *ᵥ x ∈ tsupport ⇑(P i j) := by
  have hc : Continuous fun x : Point 2 => timeFlip *ᵥ x := by fun_prop
  refine closure_minimal (s := Function.support ⇑(reflected P i j)) (fun y hy => ?_)
    ((isClosed_tsupport _).preimage hc) hx
  refine subset_tsupport _ fun h => hy ?_
  rw [reflected_apply,h,mul_zero]

theorem reflected_compact {P : Potential} (hP : ∀ i j, HasCompactSupport ⇑(P i j)) (i j : Fin 3) :
    HasCompactSupport ⇑(reflected P i j) := by
  have hc : Continuous fun x : Point 2 => timeFlip *ᵥ x := by fun_prop
  refine ((hP i j).image hc).of_isClosed_subset (isClosed_tsupport _) fun x hx => ?_
  exact ⟨_,reflected_places hx,timeFlip_twice x⟩

theorem integral_flip {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Point 2 → F) :
    (∫ x, f (timeFlip *ᵥ x)) = ∫ x, f x := by
  let e : Point 2 ≃ₜ Point 2 := ⟨Function.Involutive.toPerm _ timeFlip_twice,by
    change Continuous fun x : Point 2 => timeFlip *ᵥ x
    fun_prop,by
    change Continuous fun x : Point 2 => timeFlip *ᵥ x
    fun_prop⟩
  exact timeFlip_volume.integral_comp e.measurableEmbedding f

/-- A continuous function supported in a compact set, times a function which
is continuous near that set. -/
theorem integrable_places {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {C O : Set (Point 2)}
    (hC : IsCompact C) (hO : C ⊆ O) {φ : Point 2 → ℝ} (hφ : Continuous φ) (h₀ : ∀ x ∉ C, φ x = 0)
    {f : Point 2 → F} (hf : ContinuousOn f O) : Integrable fun x => φ x • f x := by
  refine (integrableOn_iff_integrable_of_support_subset (s := C) fun x hx => ?_).mp
    ((hφ.continuousOn.smul (hf.mono hO)).integrableOn_compact hC)
  by_contra h
  exact hx (by simp only [h₀ x h,zero_smul])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
