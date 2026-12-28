module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Values

/-! A nonnegative additive content dominated by a finite measure
is countably additive. This applies without a countability condition
on the space of magnetic coordinates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory
open scoped Topology Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {v : Set Ω → ℝ}

theorem content_measure (hv : ∀ E, v E ∈ Set.Icc 0 (μ.real E))
    (ha : ∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → v (E ∪ F) = v E + v F) :
    ∃ ρ : Measure Ω, ρ ≤ μ ∧ ∀ E, MeasurableSet E → ρ.real E = v E := by
  have hz : v ∅ = 0 := le_antisymm (by simpa using (hv ∅).2) (hv ∅).1
  let m := fun E (_ : MeasurableSet E) => ENNReal.ofReal (v E)
  have hm : m ∅ MeasurableSet.empty = 0 := by simp [m,hz]
  have hsum (f : ℕ → Set Ω) (hf : ∀ i, MeasurableSet (f i))
      (hd : Pairwise (Function.onFun Disjoint f)) :
      m (⋃ i, f i) (MeasurableSet.iUnion hf) = ∑' i, m (f i) (hf i) := by
    let A := fun s : Finset ℕ => ⋃ k ∈ s, f k
    let E := ⋃ k, f k
    have he : MeasurableSet E := MeasurableSet.iUnion hf
    have hb (s) : MeasurableSet (A s) := MeasurableSet.biUnion s.countable_toSet fun k _ => hf k
    have hh (s) : v (A s) = ∑ k ∈ s, v (f k) := by
      induction s using Finset.induction_on with
      | empty => simp [A,hz]
      | @insert k s hk ih =>
        have hu : A (insert k s) = f k ∪ A s := by simp [A]
        have hs : Disjoint (f k) (A s) := by
          refine Set.disjoint_iUnion_right.mpr fun j => Set.disjoint_iUnion_right.mpr
            fun hj => hd ?_
          exact fun he => hk (he ▸ hj)
        rw [hu,ha _ _ (hf k) (hb s) hs,ih,Finset.sum_insert hk]
    have ho : Monotone A := fun _ _ h => Set.biUnion_subset_biUnion_left h
    have hu : (⋃ s, A s) = E := by
      ext x
      simp only [E,A,Set.mem_iUnion]
      exact ⟨fun ⟨_,i,_,hi⟩ => ⟨i,hi⟩,fun ⟨i,hi⟩ => ⟨{i},i,Finset.mem_singleton_self _,hi⟩⟩
    have ht : Tendsto (fun s => μ.real (A s)) atTop (𝓝 (μ.real E)) := by
      have h := tendsto_measure_iUnion_atTop (μ := μ) ho
      rw [hu] at h
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
    have hl : HasSum (fun k => v (f k)) (v E) := by
      have hlim := ((ht.sub_const (μ.real E)).add_const (v E))
      rw [sub_self,zero_add] at hlim
      have hle (s) : μ.real (A s) - μ.real E + v E ≤ ∑ k ∈ s, v (f k) ∧
          (∑ k ∈ s, v (f k)) ≤ v E := by
        have hs : A s ⊆ E := Set.iUnion₂_subset fun k _ => Set.subset_iUnion f k
        have hd' := ha (E \ A s) (A s) (he.diff (hb s)) (hb s) Set.disjoint_sdiff_left
        rw [Set.sdiff_union_of_subset hs] at hd'
        have hi := hv (E \ A s)
        rw [measureReal_sdiff hs (hb s)] at hi
        rw [← hh]
        constructor <;> linarith only [hi.1,hi.2,hd']
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
        (fun s => (hle s).1) (fun s => (hle s).2)
    exact (congrArg ENNReal.ofReal hl.tsum_eq.symm).trans
      (ENNReal.ofReal_tsum_of_nonneg (fun i => (hv (f i)).1) hl.summable)
  let ρ := Measure.ofMeasurable m hm (@hsum)
  have hp (E) (hE : MeasurableSet E) : ρ E = ENNReal.ofReal (v E) :=
    Measure.ofMeasurable_apply _ hE
  refine ⟨ρ,Measure.le_iff.mpr (fun E hE => ?_),fun E hE => ?_⟩
  · rw [hp _ hE]
    exact (ENNReal.ofReal_le_ofReal (hv E).2).trans_eq (ofReal_measureReal (measure_ne_top _ _))
  rw [measureReal_def,hp _ hE,ENNReal.toReal_ofReal (hv E).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
