module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Label

/-! A chamber code on the actual first layer of the cube.
Use the strict largest near prediction, with ties sent to zero.
In each sector its probability of error is bounded by the sum of
unmatched pairings of the original positive preparations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Chamber

open MeasureTheory Filter
open scoped Topology ENNReal Classical

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] {ι : Type*}
  {A : Finset Site} {p q : Pair}

private theorem nonnegative (A : Finset Site) (p : Pair) (σ : Spin) :
    0 ≤ predict A p.X σ := by
  change 0 ≤ StatisticalMechanics.resample NonGaussian.betaChi A p.X σ
  rw [← StatisticalMechanics.integral_updateLaw]
  exact integral_nonneg p.near_nonneg

def duel (A : Finset Site) (p q : Pair) :=
  {σ | predict A p.X σ ≤ predict A q.X σ}

theorem error (hp : DependsOn p.X (A : Set Site)) (hq : DependsOn q.X (A : Set Site))
    (hy : DependsOn p.Y (A : Set Site)ᶜ) :
    (fieldMeasure p).toMeasure.real (duel A p q) ≤ ∫ σ, q.X σ * p.Y σ ∂vacuum := by
  let E := duel A p q
  have hm : MeasurableSet E := measurableSet_le (predict A p.X).continuous.measurable
    (predict A q.X).continuous.measurable
  have hd : DependsOn (E.indicator p.Y) (A : Set Site)ᶜ := by
    intro σ τ he
    have hz : ∀ x ∈ (rim A : Set Site), σ x = τ x :=
      fun x h => he x (Finset.mem_sdiff.mp h).2
    have heq : σ ∈ E ↔ τ ∈ E := by
      change predict A p.X σ ≤ predict A q.X σ ↔ predict A p.X τ ≤ predict A q.X τ
      rw [predict_depends hp hz,predict_depends hq hz]
    by_cases h : σ ∈ E
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (heq.mp h),hy he]
    rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt heq.mpr h)]
  have he : (fieldMeasure p).toMeasure.real E =
      ∫ σ, p.X σ * E.indicator p.Y σ ∂vacuum := by
    rw [← integral_indicator_one hm]
    change (∫ σ, E.indicator (fun _ => (1:ℝ)) σ
      ∂vacuum.withDensity (fun σ => ENNReal.ofReal (p.source σ))) = _
    rw [integral_withDensity_eq_integral_toReal_smul p.source_measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [ENNReal.toReal_ofReal (p.source_nonneg σ),smul_eq_mul]
    by_cases h : σ ∈ E <;> simp [h,Pair.source]
  rw [he,Wall.pull p.X (p.Y.continuous.measurable.indicator hm) hd
    ((Wall.integrable p.Y).indicator hm),Wall.pull q.X p.Y.continuous.measurable hy
    (Wall.integrable p.Y)]
  have hi : Integrable (fun σ => predict A p.X σ * E.indicator p.Y σ) vacuum :=
    ((Wall.integrable p.Y).indicator hm).bdd_mul
      (predict A p.X).continuous.aestronglyMeasurable
      (.of_forall (predict A p.X).norm_coe_le_norm)
  refine integral_mono hi (Wall.integrable (predict A q.X * p.Y)) fun σ => ?_
  by_cases h : σ ∈ E
  · rw [Set.indicator_of_mem h]
    exact mul_le_mul_of_nonneg_right h (p.far_nonneg σ)
  rw [Set.indicator_of_notMem h,mul_zero]
  exact mul_nonneg (nonnegative _ _ _) (p.far_nonneg σ)

def wins (A : Finset Site) (P : Γ → Pair) (g : Γ) (σ : Spin) :=
  ∀ k : {k : Γ // k ≠ g}, predict A (P k).X σ < predict A (P g).X σ

def read (A : Finset Site) (P : Γ → Pair) (σ : Spin) :=
  ∑ g, if wins A P g σ then g else 0

theorem exact_read {P : Γ → Pair} {g : Γ} {σ : Spin} (h : wins A P g σ) :
    read A P σ = g := by
  rw [read,Finset.sum_eq_single g,ite_eq_left h]
  · intro k _ hk
    exact ite_eq_right fun he => (h ⟨k,hk⟩).asymm (he ⟨g,hk.symm⟩)
  simp

theorem local_read {P : Γ → Pair} (h : ∀ g, DependsOn (P g).X (A : Set Site)) :
    DependsOn (read A P) (rim A : Set Site) := by
  intro σ τ he
  have hh (g : Γ) := predict_depends (h g) he
  refine Finset.sum_congr rfl fun g _ => ?_
  have hw : wins A P g σ ↔ wins A P g τ := by
    unfold wins
    simp_rw [hh]
  by_cases hs : wins A P g σ
  · rw [ite_eq_left hs,ite_eq_left (hw.mp hs)]
  rw [ite_eq_right hs,ite_eq_right (mt hw.mpr hs)]

variable [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

theorem measurable_read (A : Finset Site) (P : Γ → Pair) : Measurable (read A P) := by
  let : MeasurableAdd₂ Γ := ⟨measurable_of_countable _⟩
  refine Finset.measurable_sum _ fun g _ => Measurable.ite ?_ measurable_const measurable_const
  change MeasurableSet {σ | ∀ k : {k : Γ // k ≠ g},
    predict A (P k).X σ < predict A (P g).X σ}
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => measurableSet_lt
    (predict _ _).continuous.measurable (predict _ _).continuous.measurable

variable {l : Filter ι} {U : ι → Finset Site} {P : ι → Γ → Pair}

/-- No finite magnetic test or continuum law is involved in defining
the code. The supports and mixed means need hold only eventually. -/
theorem classify
    (hn : ∀ᶠ i in l, ∀ g, DependsOn (P i g).X (U i : Set Site) ∧
      DependsOn (P i g).Y (U i : Set Site)ᶜ)
    (hc : ∀ g k, k ≠ g → Tendsto (fun i =>
      ∫ σ, (P i k).X σ * (P i g).Y σ ∂vacuum) l (𝓝 0)) :
    ∃ q : ι → Spin → Γ, (∀ i, Measurable (q i)) ∧
      (∀ i, DependsOn (q i) (rim (U i) : Set Site)) ∧
      ∀ g, Sector l (fun i => (fieldMeasure (P i g)).toMeasure) q g := by
  let ok := fun i => ∀ g, DependsOn (P i g).X (U i : Set Site)
  let q := fun i => if ok i then read (U i) (P i) else fun _ => (0 : Γ)
  refine ⟨q,fun i => ?_,fun i => ?_,fun g => ?_⟩
  · unfold q
    split
    · exact measurable_read ..
    exact measurable_const
  · unfold q
    split
    · exact local_read (by assumption)
    exact fun _ _ _ => rfl
  have ht := tendsto_finsetSum (Finset.univ.erase g) (fun k hk =>
    hc g k (Finset.mem_erase.mp hk).1)
  rw [Finset.sum_const_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hn] with i hi
  let E := fun k => duel (U i) (P i g) (P i k)
  have he : {σ | q i σ ≠ g} ⊆ ⋃ k ∈ Finset.univ.erase g, E k := by
    intro σ hσ
    have h₀ : ok i := fun k => (hi k).1
    have hbad : ¬ wins (U i) (P i) g σ := by
      intro hh
      apply hσ
      simp only [q,ite_eq_left h₀,exact_read hh]
    obtain ⟨⟨k,hk⟩,he⟩ := not_forall.mp hbad
    exact Set.mem_iUnion₂.mpr ⟨k,Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩,le_of_not_gt he⟩
  refine (measureReal_mono he (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ E).trans ?_)
  exact Finset.sum_le_sum fun k _ => error (hi g).1 (hi k).1 (hi g).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Chamber
