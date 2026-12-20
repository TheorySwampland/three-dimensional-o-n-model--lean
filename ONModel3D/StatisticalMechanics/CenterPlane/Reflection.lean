module

public import ONModel3D.StatisticalMechanics.CenterPlane.BoxPositive
import Mathlib.Topology.Ultrafilter

/-! Reflection through a central coordinate plane in any weak cluster of
free cubes. Tests may depend on the full closed half-space, including the
plane itself, as in center-plane/diamond.md, lines 3–10 and
center-plane/short.md, lines 46–61. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
open scoped Topology

variable {N : ℕ+} {β : ℝ} {σ : ℕ → SpinConfiguration N}
    {μ : ProbabilityMeasure (SpinConfiguration N)}

def Reflects (k : Fin 3) (μ : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  MeasurePreserving (fun ω : SpinConfiguration N => ω ∘ axisReflection k 0)
    μ.toMeasure μ.toMeasure

def Positive (k : Fin 3) (μ : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ F : SpinConfiguration N → ℝ, Continuous F → DependsOn F {x : Site | 0 ≤ x k} →
    0 ≤ ∫ ω, F ω * F (ω ∘ axisReflection k 0) ∂μ.toMeasure

/-- An exterior extension does not affect the eventual integral of any
fixed cylinder, so the same weak clusters work for every extension. -/
theorem free_cluster_exterior
    (hc : MapClusterPt μ atTop (fun n => volumeLaw β (box n) 0 (σ n)))
    (τ : ℕ → SpinConfiguration N) :
    MapClusterPt μ atTop (fun n => volumeLaw β (box n) 0 (τ n)) := by
  obtain ⟨U, hU, ht⟩ := mapClusterPt_iff_ultrafilter.mp hc
  refine mapClusterPt_iff_ultrafilter.mpr ⟨U, hU, tendsto_iff_observe.mpr ?_⟩
  intro S F
  exact (tendsto_iff_observe.mp ht S F).congr'
    (((eventually_integral_free β σ S F).trans (eventually_integral_free β τ S F).symm).filter_mono hU)

private theorem continuous_reflect (k : Fin 3) :
    Continuous (fun ω : SpinConfiguration N => ω ∘ axisReflection k 0) :=
  continuous_pi fun x => continuous_apply (axisReflection k 0 x)

private theorem fill_reflect (k : Fin 3) (r : ℕ) (s : Spin N) (η : Pattern N (box r)) :
    fillRegion (box r) (fun _ => s) (η ∘ (boxMirror k r).flip) =
      fillRegion (box r) (fun _ => s) η ∘ axisReflection k 0 :=
  (Wall.sitePlane k).fill_flip (reflect_mem_box k r) s η

private theorem reflects_box (k : Fin 3) (β : ℝ) (r : ℕ) (s : Spin N) :
    Reflects k (volumeLaw β (box r) 0 (fun _ => s)) := by
  have hr := continuous_reflect (N := N) k
  have hf := continuous_fill (box r) (fun _ => s)
  refine ⟨hr.measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_⟩
  have hc : Continuous (fun ω : SpinConfiguration N => F (ω ∘ axisReflection k 0)) :=
    F.continuous.comp hr
  rw [integral_map hr.measurable.aemeasurable F.continuous.aestronglyMeasurable,
    volumeLaw, ProbabilityMeasure.toMeasure_map,
    integral_map hf.measurable.aemeasurable hc.aestronglyMeasurable,
    integral_map hf.measurable.aemeasurable F.continuous.aestronglyMeasurable]
  simpa only [Function.comp_apply, fill_reflect] using
    box_integral_flip β k r (F.continuous.comp hf)

private theorem positive_box (k : Fin 3) (β : ℝ) (r : ℕ) (s : Spin N) :
    Positive k (volumeLaw β (box r) 0 (fun _ => s)) := by
  intro F hF hd
  have hf := continuous_fill (box r) (fun _ => s)
  have hc : Continuous (fun ω => F ω * F (ω ∘ axisReflection k 0)) :=
    hF.mul (hF.comp (continuous_reflect k))
  rw [volumeLaw, ProbabilityMeasure.toMeasure_map,
    integral_map hf.measurable.aemeasurable hc.aestronglyMeasurable]
  have h (η ζ : Pattern N (box r)) (he : ∀ x : ↥(box r), 0 ≤ x.val k → η x = ζ x) :
      F (fillRegion (box r) (fun _ => s) η) = F (fillRegion (box r) (fun _ => s) ζ) := by
    apply hd
    intro x hx
    by_cases hm : x ∈ box r
    · simp only [fillRegion, dite_eq_left hm, he ⟨x, hm⟩ hx]
    · simp only [fillRegion, dite_eq_right hm]
  simpa only [Function.comp_apply, fill_reflect] using box_positive β k r (hF.comp hf) h

theorem reflects_of_free_cluster (k : Fin 3)
    (hc : MapClusterPt μ atTop (fun n => volumeLaw β (box n) 0 (σ n))) : Reflects k μ := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  have hr := continuous_reflect (N := N) k
  have he : μ.map (fun ω => ω ∘ axisReflection k 0) = μ :=
    (isClosed_eq (ProbabilityMeasure.continuous_map hr) continuous_id).mem_of_mapClusterPt
      (free_cluster_exterior hc (fun _ _ => s)) (Eventually.of_forall fun r =>
        ProbabilityMeasure.toMeasure_injective (reflects_box k β r s).map_eq)
  exact ⟨hr.measurable, congrArg ProbabilityMeasure.toMeasure he⟩

theorem positive_of_free_cluster (k : Fin 3)
    (hc : MapClusterPt μ atTop (fun n => volumeLaw β (box n) 0 (σ n))) : Positive k μ := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  intro F hF hd
  let G : C(SpinConfiguration N, ℝ) :=
    ⟨fun ω => F ω * F (ω ∘ axisReflection k 0), hF.mul (hF.comp (continuous_reflect k))⟩
  exact (isClosed_le continuous_const (ProbabilityMeasure.continuous_integral_continuousMap G))
    |>.mem_of_mapClusterPt (free_cluster_exterior hc (fun _ _ => s))
      (Eventually.of_forall fun r => positive_box k β r s F hF hd)

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
