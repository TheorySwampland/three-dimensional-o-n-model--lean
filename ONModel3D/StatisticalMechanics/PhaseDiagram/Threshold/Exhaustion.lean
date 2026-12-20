module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Definition

/-! Divergence of the full susceptibility along an exhaustion with a
nonsummable limit, continuity/boundary.md, lines 27–29, and
os/vector/fixed.md, lines 44–54. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open Filter MeasureTheory
open scoped Topology

theorem tendsto_chi {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}
    {ι : Type*} {l : Filter ι} {t : ι → ℝ} {a : ι → Side}
    (hb : 0 < β) (ht : Tendsto t l (𝓝 β)) (ha : Tendsto (fun i => (a i).val) l atTop)
    (hu : Tendsto (fun i => torusState N (t i) (project (a i))) l (𝓝 μ))
    (hp : ∀ x, 0 ≤ spinTwoPoint μ x) (hs : ¬ Summable (spinTwoPoint μ)) :
    Tendsto (fun i => chi N (t i) (a i)) l atTop := by
  refine tendsto_atTop.mpr fun C => ?_
  obtain ⟨r, hr⟩ := ((local_unbounded hp hs).eventually_gt_atTop C).exists
  have h := ((continuous_local N r).tendsto μ).comp hu
  filter_upwards [ht.eventually_const_le hb, eventually_injective ha (box r),
    h.eventually_const_lt hr] with i hi hinj hlocal
  exact hlocal.le.trans (local_le N hi (a i) hinj)

theorem exists_sides : ∃ a : ℕ → Side, Tendsto (fun i => (a i).val) atTop atTop := by
  refine ⟨fun i => ⟨(i+2)+(i+2), ⟨i+2, rfl⟩, by omega⟩, ?_⟩
  exact tendsto_atTop_mono (fun i => by change i ≤ (i+2)+(i+2); omega) tendsto_id

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
