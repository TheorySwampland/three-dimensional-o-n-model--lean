module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.BlueLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Exterior
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Logic.Equiv.List
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! A bounded invariant weight on count configurations can be approximated
by bounded cylinder tests outside any prescribed set of internal bonds.
Moving the tests preserves the errors in measure. A subsequence thus works
for integrals against any fixed integrable count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

namespace XY
namespace Current

variable {ν : Measure Counts} [IsFiniteMeasure ν] {F : Counts → ℝ}

theorem LocalCounts.shift (h : LocalCounts F) (x : Site) : LocalCounts (F ∘ shiftCounts x) := by
  obtain ⟨S,hs⟩ := h
  refine ⟨S.map (moveArrow x).toEmbedding,fun m n he => hs _ _ ?_⟩
  exact fun a ha => he _ (Finset.mem_map.mpr ⟨a,ha,rfl⟩)

theorem LocalCounts.exists_outside (h : LocalCounts F) (Λ : Finset Site) :
    ∃ x : Site, Outside Λ (F ∘ shiftCounts x) := by
  obtain ⟨S,hs⟩ := h
  obtain ⟨x,hx⟩ := exists_move_disjoint Λ (sites (arrows S))
  refine ⟨x,fun m n he => hs _ _ ?_⟩
  intro a ha
  apply he (moveArrow x a)
  intro hi
  exact Finset.disjoint_left.mp hx
    ((mem_move x a.1.1).mpr (source_mem (arrows S) ⟨a,ha⟩)) (mem_internal.mp hi).1

theorem exists_local_counts_ae (hm : Measurable F)
    (hb : ∀ᵐ m ∂ν, F m ∈ Set.Icc (0:ℝ) 1) :
    ∃ f : ℕ → Counts → ℝ, (∀ n, LocalCounts (f n)) ∧
      (∀ n m, f n m ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ᵐ m ∂ν, Tendsto (fun n => f n m) atTop (𝓝 (F m)) := by
  obtain ⟨s,hs,ht⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset LatticeArrow)
  let P := Filtration.piFinset (X := fun _ : LatticeArrow => ℕ)
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Counts) :=
    ⟨fun n => P (s n),fun _ _ h => P.mono (hs h),fun n => P.le _⟩
  have htop : (⨆ n, ℱ n) = (inferInstance : MeasurableSpace Counts) := by
    refine le_antisymm (iSup_le fun n => ℱ.le n) ?_
    change (⨆ i, (inferInstance : MeasurableSpace ℕ).comap (fun m : Counts => m i)) ≤ _
    refine iSup_le fun i => ?_
    obtain ⟨n,hn⟩ := (ht.eventually (eventually_ge_atTop ({i} : Finset LatticeArrow))).exists
    have hi := hn (Finset.mem_singleton_self i)
    refine le_iSup_of_le n ?_
    have hv : Measurable (fun z : ↥(s n) → ℕ => z ⟨i,hi⟩) := measurable_pi_apply _
    have hle := MeasurableSpace.comap_mono
      (g := (s n).restrict (π := fun _ => ℕ)) hv.comap_le
    rw [MeasurableSpace.comap_comp] at hle
    exact hle
  have hi : Integrable F ν := (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (by
    filter_upwards [hb] with m h
    rw [Real.norm_of_nonneg h.1]
    exact h.2)
  let u := fun n => ν[F | ℱ n]
  have htend : ∀ᵐ m ∂ν, Tendsto (fun n => u n m) atTop (𝓝 (F m)) :=
    hi.tendsto_ae_condExp (ℱ := ℱ) (by rw [htop]; exact hm.stronglyMeasurable)
  refine ⟨fun n m => min (max (u n m) 0) 1,?_,?_,?_⟩
  · intro n
    have hu : Measurable[MeasurableSpace.pi.comap ((s n).restrict (π := fun _ => ℕ))]
        (u n) := stronglyMeasurable_condExp.measurable
    refine ⟨s n,fun m k h => ?_⟩
    have he : u n m = u n k := hu.factorsThrough (funext fun i => h i.val i.property)
    dsimp only
    rw [he]
  · exact fun _ _ => ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩
  · filter_upwards [htend,hb] with m ht' h
    simpa only [max_eq_left h.1,min_eq_left h.2] using
      (ht'.max (tendsto_const_nhds (x := (0:ℝ)))).min (tendsto_const_nhds (x := (1:ℝ)))

theorem exists_outside_counts_ae (ht : ∀ x, MeasurePreserving (shiftCounts x) ν ν)
    (hm : Measurable F) (hb : ∀ᵐ m ∂ν, F m ∈ Set.Icc (0:ℝ) 1)
    (hinv : ∀ x, F ∘ shiftCounts x =ᵐ[ν] F) (Λ : Finset Site) :
    ∃ f : ℕ → Counts → ℝ, (∀ n, LocalCounts (f n)) ∧ (∀ n, Outside Λ (f n)) ∧
      (∀ n m, f n m ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ᵐ m ∂ν, Tendsto (fun n => f n m) atTop (𝓝 (F m)) := by
  obtain ⟨g,hl,hg,hlim⟩ := exists_local_counts_ae hm hb
  choose a ha using fun n => (hl n).exists_outside Λ
  let u := fun n => g n ∘ shiftCounts (a n)
  have hconv := tendstoInMeasure_of_tendsto_ae
    (fun n => (hl n).measurable.aestronglyMeasurable) hlim
  have hu : TendstoInMeasure ν u atTop F := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hconv ε hε) (fun _ => zero_le) (fun n => ?_)
    apply le_trans _ ((ht (a n)).measure_preimage_le _)
    apply measure_mono_ae
    filter_upwards [hinv (a n)] with m h
    change ε ≤ edist (u n m) (F m) → ε ≤ edist (u n m) ((F ∘ shiftCounts (a n)) m)
    rw [h]
    exact id
  obtain ⟨r,_,hr⟩ := hu.exists_seq_tendsto_ae
  exact ⟨u ∘ r,fun n => (hl (r n)).shift _,fun n => ha (r n),fun n _ => hg (r n) _,hr⟩

end Current
end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
