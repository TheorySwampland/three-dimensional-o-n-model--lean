module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.Geometry
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.ProperSpace

/-! A separated kernel may be integrated in the spatial variables while its distinct times vary. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord

open Critical Filter MeasureTheory QFTInfra.Foundation Set
open Critical.Rotation (Plane)
open scoped ContDiff Topology BigOperators

variable {k : ℕ}

theorem isOpen_injective_times (k : ℕ) : IsOpen {u : Fin k → ℝ | Function.Injective u} := by
  classical
  let E (i j : Fin k) : Set (Fin k → ℝ) := if i = j then univ else {u | u i ≠ u j}
  have he : {u : Fin k → ℝ | Function.Injective u} = ⋂ i, ⋂ j, E i j := by
    ext u
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro hu i j
      by_cases h : i = j
      · simp [E,h]
      · exact by simpa only [E,ite_eq_right h,mem_ofPred_eq] using hu.ne h
    · intro hu i j h
      by_contra hne
      exact (show u i ≠ u j from by simpa only [E,ite_eq_right hne,mem_ofPred_eq] using hu i j) h
  rw [he]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  unfold E
  split
  · exact isOpen_univ
  · exact isOpen_ne_fun (continuous_apply i) (continuous_apply j)

variable {K : Config 2 k → ℝ} {ψ : Fin k → Plane → ℝ}

private theorem continuous_spatialWeight (hψ : ∀ i, Continuous (ψ i)) :
    Continuous (fun x : Fin k → Plane => ∏ i, ψ i (x i)) :=
  continuous_finsetProd _ fun i _ => (hψ i).comp (continuous_apply i)

private theorem spatialWeight_zero {x : Fin k → Plane}
    (hx : x ∉ univ.pi (fun i => tsupport (ψ i))) : (∏ i, ψ i (x i)) = 0 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, x i ∉ tsupport (ψ i) := by
    by_contra! h
    exact hx (mem_univ_pi.mpr h)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (notMem_tsupport_iff_eventuallyEq.mp hi).self_of_nhds

theorem planeIntegral_continuousAt (hK : ContinuousOn K {x | Function.Injective x})
    (hψ : ∀ i, Continuous (ψ i)) (hc : ∀ i, HasCompactSupport (ψ i))
    {t : Fin k → ℝ} (ht : Function.Injective t) : ContinuousAt (planeIntegral K ψ) t := by
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp (isOpen_injective_times k) t ht
  let U := Metric.closedBall t (r/2)
  let P := univ.pi (fun i => tsupport (ψ i))
  let b (x : Fin k → Plane) := ∏ i, ψ i (x i)
  let G (v : (Fin k → ℝ) × (Fin k → Plane)) := K (coordinates k v)
  have hU : U ⊆ {u | Function.Injective u} :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hr'
  have hG : ContinuousOn G (U ×ˢ (univ : Set (Fin k → Plane))) :=
    hK.comp (continuous_coordinates k).continuousOn (fun v hv => coordinates_injective (hU hv.1) v.2)
  have hP : IsCompact P := isCompact_univ_pi fun i => hc i
  have hb : Integrable b := (continuous_spatialWeight hψ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hP fun x hx => by
      by_contra h
      exact hx (spatialWeight_zero h))
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t (r/2)).prod hP).bddAbove_image
    ((hG.mono (prod_mono Subset.rfl (subset_univ _))).norm)
  have he : ∀ᶠ u in 𝓝 t, u ∈ U :=
    Metric.closedBall_mem_nhds _ (half_pos hr)
  have hC' (u : Fin k → ℝ) (hu : u ∈ U) (x : Fin k → Plane) :
      ‖G (u,x) * b x‖ ≤ max C 0 * ‖b x‖ := by
    by_cases hx : x ∈ P
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hC ⟨(u,x),⟨hu,hx⟩,rfl⟩).trans (le_max_left _ _)) (norm_nonneg _)
    ·
      simp only [show b x = 0 from spatialWeight_zero hx,mul_zero,norm_zero,le_refl]
  change Tendsto (fun u => ∫ x, G (u,x) * b x) (𝓝 t) (𝓝 (∫ x, G (t,x) * b x))
  refine tendsto_integral_filter_of_dominated_convergence (fun x => max C 0 * ‖b x‖)
    (he.mono fun u hu => ?_) (he.mono fun u hu => .of_forall (hC' u hu)) (hb.norm.const_mul _) ?_
  · exact ((hK.comp_continuous ((continuous_coordinates k).comp
        (continuous_const.prodMk continuous_id)) (fun x => coordinates_injective (hU hu) x)).mul
      (continuous_spatialWeight hψ)).aestronglyMeasurable
  refine .of_forall fun x => ?_
  have hux : ContinuousAt (fun u => G (u,x)) t := by
    have ht' : (t,x) ∈ U ×ˢ (univ : Set (Fin k → Plane)) :=
      ⟨Metric.mem_closedBall_self (half_pos hr).le, mem_univ _⟩
    have hnb : U ×ˢ (univ : Set (Fin k → Plane)) ∈ 𝓝 (t,x) := prod_mem_nhds he univ_mem
    let A (u : Fin k → ℝ) := (u,x)
    have hA : ContinuousAt A t := (continuous_id.prodMk continuous_const).continuousAt
    have h' : ContinuousAt G (A t) := (hG _ ht').continuousAt hnb
    exact h'.comp hA
  exact (hux.mul continuousAt_const).tendsto

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord
end
