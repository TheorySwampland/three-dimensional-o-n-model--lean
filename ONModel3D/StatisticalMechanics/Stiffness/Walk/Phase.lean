module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Count
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Persist
import ONModel3D.StatisticalMechanics.Stiffness.Color.Positive
import ONModel3D.StatisticalMechanics.Stiffness.Cut.Input

/-! An ordered phase satisfies the conditions under which the paths are used, and
almost every environment is inner. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Set
open Color hiding climb
open Mark (Axes)
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem measurableSet_inner (hβ : 0 ≤ β) (E : Axes N) : MeasurableSet (inner β E) := by
  have h : inner β E = ⋂ x, {η | 0 < coordinate E.p η x} ∩ ({η | 0 < coordinate E.q η x} ∩
      ({η | 0 < magnet β 0 (amplitude E.p η) x} ∩ {η | 0 < magnet β 0 (amplitude E.q η) x})) := by
    ext η
    simp only [inner, mem_ofPred_eq, mem_iInter, mem_inter_iff]
    rfl
  rw [h]
  exact MeasurableSet.iInter fun x =>
    (measurableSet_lt measurable_const (measurable_coordinate E.p x)).inter
      ((measurableSet_lt measurable_const (measurable_coordinate E.q x)).inter
        ((measurableSet_lt measurable_const (measurable_magnet hβ 0 (Local.axisP E) x)).inter
          (measurableSet_lt measurable_const (measurable_magnet hβ 0 (Local.axisQ E) x))))

/-- Almost every environment of a phase has positive coordinates and mean signs. -/
theorem ae_inner (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) :
    ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E := by
  rw [shade, ProbabilityMeasure.toMeasure_map]
  refine (ae_map_iff (continuous_cover E).aemeasurable (measurableSet_inner hβ.le E)).mpr ?_
  filter_upwards [ae_positive hβ hν ha] with σ h
  refine mem_inner (cover_mem E σ) (fun x => ?_) (fun x => ?_) (fun x => ?_) fun x => ?_
  · rw [amplitude_p_cover]
    exact (h x).1.1
  · rw [amplitude_q_cover]
    exact (h x).2.1
  · rw [amplitude_p_cover]
    exact (h x).1.2.1
  · rw [amplitude_q_cover]
    exact (h x).2.2.1

/-- The paths may be used in an ordered phase. -/
theorem walks (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) : Walks β E ν where
  nonneg := hβ.le
  gibbs := hν.gibbs
  signs := Cut.disintegrates hβ hν ha
  lively := (ae_inner hβ hν ha).mono fun _ h x => lively_of_inner h x

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
