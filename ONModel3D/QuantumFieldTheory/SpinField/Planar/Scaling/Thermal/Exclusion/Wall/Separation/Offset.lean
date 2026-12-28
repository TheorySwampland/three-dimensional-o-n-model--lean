module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Compare

/-! The full planar charge can use a second label from the retained
part of the extended plane. Joint convergence is only tested along
the graph of the prescribed translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory Filter StatisticalMechanics
open scoped Topology Classical

variable {Γ ι : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace Γ]
  [MeasurableSingletonClass Γ] {l : Filter ι} {μ : ι → Measure Spin}
  {L a : ι → Spin → Γ} {k : Γ} {H J D : ι → Set Site}

def offset (L a : ι → Spin → Γ) (i : ι) (σ : Spin) := L i σ - a i σ

theorem offset_measurable (hl : ∀ i, Measurable (L i)) (ha : ∀ i, Measurable (a i))
    (i : ι) : Measurable (offset L a i) :=
  (measurable_of_countable (fun p : Γ × Γ => p.1 - p.2)).comp ((hl i).prodMk (ha i))

omit [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ] in
theorem offset_on (hl : ∀ i, DependsOn (L i) (D i)) (ha : ∀ i, DependsOn (a i) (D i))
    (i : ι) : DependsOn (offset L a i) (D i) :=
  fun _ _ he => congrArg₂ (· - ·) (hl i he) (ha i he)

theorem Sector.of_offset [∀ i, IsProbabilityMeasure (μ i)]
    (hl : ∀ i, Measurable (L i)) (ha : ∀ i, Measurable (a i))
    (p : ProbabilityMeasure Γ)
    (h : ∀ g, Tendsto (fun i => (μ i).real {σ | L i σ = g ∧ a i σ = g - k}) l
      (𝓝 (p.toMeasure.real {g}))) :
    Sector l μ (offset L a) k := by
  have hs := integral_countable (integrable_const (μ := p.toMeasure) (1 : ℝ))
  simp only [integral_const,probReal_univ,smul_eq_mul,mul_one] at hs
  have ht := (mix_summable p).hasSum
  rw [← hs] at ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨s,h₁⟩ := (ht.eventually_const_lt (sub_lt_self (1 : ℝ) hε)).exists
  have hu := tendsto_finsetSum s (fun g _ => h g)
  filter_upwards [hu.eventually_const_lt h₁] with i hi
  let E := fun g => {σ | L i σ = g ∧ a i σ = g - k}
  have he (g) : MeasurableSet (E g) := (hl i (measurableSet_singleton g)).inter
    (ha i (measurableSet_singleton (g - k)))
  have hd : Set.PairwiseDisjoint (↑s) E := fun x _ y _ hxy =>
    Set.disjoint_left.mpr fun _ hx hy => hxy (hx.1.symm.trans hy.1)
  have ht' : 1 - ε < (μ i).real (⋃ g ∈ s, E g) := by
    rw [measureReal_biUnion_finset hd (fun g _ => he g)]
    exact hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  refine (measureReal_mono (s₂ := (⋃ g ∈ s, E g)ᶜ) ?_ (measure_ne_top _ _)).trans_lt ?_
  · intro σ hσ h'
    obtain ⟨g,_,h₃,h₄⟩ := Set.mem_iUnion₂.mp h'
    exact hσ (by unfold offset; rw [h₃,h₄,sub_sub_cancel])
  have hm : MeasurableSet (⋃ g ∈ s, E g) := MeasurableSet.biUnion s.countable_toSet fun g _ => he g
  rw [probReal_compl_eq_one_sub hm]
  linarith only [ht']

theorem Sector.increment (h : Sector l (fun _ => vacuum) (offset L a) 0)
    (hl : ∀ i, Measurable (L i)) (ha : ∀ i, Measurable (a i))
    (hd : ∀ i, DependsOn (a i) (H i)) :
    Increment l H J L (offset L a) := by
  unfold Sector at h
  refine h.congr fun i => ?_
  let E := {σ | offset L a i σ ≠ 0}
  have hm : MeasurableSet E := (offset_measurable hl ha i (measurableSet_singleton 0)).compl
  have he : {z | L i (paste (H i) z) - offset L a i (paste (H i) z) ≠ L i z.1} =
      Prod.fst ⁻¹' E := by
    ext z
    have ht : a i (paste (H i) z) = a i z.1 := hd i fun _ hx => keep_mem _ _ hx
    change L i (paste (H i) z) - offset L a i (paste (H i) z) ≠ L i z.1 ↔
      offset L a i z.1 ≠ 0
    rw [offset,sub_sub_cancel,ht,offset,sub_ne_zero,ne_comm]
  rw [he,← map_measureReal_apply measurable_fst hm]
  change vacuum.real E = (jointDraw (J i)).fst.real E
  rw [jointDraw,Measure.fst_compProd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
end
