module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Choice

/-! Pairwise consistent real angular scores yield one measurable
classifier for countably many charges. A finite competition is chosen
at each spacing, with the size allowed to increase slowly. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory Filter
open scoped Topology Classical

variable {Γ ι : Type*} [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  [Zero Γ] {l : Filter ι} {D : ι → Set Site} {N : ι → ℕ}
  {μ : ι → Γ → Measure Spin} [∀ i k, IsFiniteMeasure (μ i k)] {X : ι → Γ → Reading}

theorem classify (hn : Tendsto N l atTop) (hx : ∀ i k, Valid (X i k))
    (hd : ∀ i k, DependsOn (X i k) (D i))
    (hc : ∀ k g, g ≠ k → Tendsto (fun i =>
      (μ i k).real {σ | X i k σ ≤ X i g σ}) l (𝓝 0)) :
    ∃ q : ι → Spin → Γ, (∀ i, Measurable (q i)) ∧ (∀ i, DependsOn (q i) (D i)) ∧
      ∀ k, Sector l (fun i => μ i k) q k := by
  obtain ⟨e,he⟩ := exists_surjective_nat Γ
  let s := fun n => insert (0:Γ) ((Finset.range n).image e)
  have hs (n) : (s n).Nonempty := ⟨0,Finset.mem_insert_self ..⟩
  let δ := fun n : ℕ => (1:ℝ)/(n+1)
  let F := fun i k g => {σ | X i k σ ≤ X i g σ}
  let P := fun i n => ∀ k ∈ s n,
    (μ i k).real (⋃ g ∈ (s n).erase k, F i k g) < δ n
  have hp (n) : ∀ᶠ i in l, P i n := by
    refine (eventually_all_finite (s n).finite_toSet).mpr fun k _ => ?_
    have ht := tendsto_finsetSum ((s n).erase k)
      (fun g hg => hc k g (Finset.mem_erase.mp hg).1)
    rw [Finset.sum_const_zero] at ht
    filter_upwards [ht.eventually_lt_const (show 0 < δ n by unfold δ; positivity)] with i hi
    exact (measureReal_biUnion_finset_le _ (F i k)).trans_lt hi
  let d := fun i => Nat.findGreatest (P i) (N i)
  have hu : Tendsto d l atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [hn.eventually_ge_atTop n,hp n] with i hi hi'
    exact Nat.le_findGreatest (P := P i) hi hi'
  have hf : ∀ᶠ i in l, P i (d i) :=
    (hp 0).mono fun i hi => Nat.findGreatest_spec (P := P i) (Nat.zero_le _) hi
  choose q hq hq' hW using fun i => winner (hs (d i)) (hx i) (hd i)
  refine ⟨q,hq,hq',fun k => ?_⟩
  obtain ⟨m,rfl⟩ := he k
  have ht : Tendsto (fun i => δ (d i)) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hf,hu.eventually_gt_atTop m] with i hi hi'
  have hm : e m ∈ s (d i) :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem e (Finset.mem_range.mpr hi'))
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hi _ hm).le
  intro σ hσ
  obtain ⟨hk,hk'⟩ := hW i σ
  exact Set.mem_iUnion₂.mpr ⟨q i σ,Finset.mem_erase.mpr ⟨hσ,hk⟩,hk' _ hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
