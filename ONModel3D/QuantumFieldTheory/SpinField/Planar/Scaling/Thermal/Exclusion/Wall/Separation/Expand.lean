module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Exterior

/-! Extend local comparison to any prescribed exterior observations.
In a countable mixture the support condition is eventual separately
for each charge. No common cutoff on the charges is required. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory Filter
open scoped Topology

variable {ι Γ : Type*} {l : Filter ι} {A : ι → Finset Site} {E : ι → Set Site}
  {μ ν : ι → Measure Spin} {N : ι → ℕ}

def InteriorTable (A : ι → Finset Site) (E : ι → Set Site) (i : ι) : Set Site :=
  (E i ∩ (A i : Set Site)) ∪ (rim (A i) : Set Site)

def ExteriorStable (l : Filter ι) (A : ι → Finset Site) (E : ι → Set Site)
    (μ : ι → Measure Spin) : Prop :=
  ∀ m : Filter ι, m ≤ l → ∀ X : ι → Reading, (∀ i, Valid (X i)) →
    (∀ i, DependsOn (X i) (E i)) →
    (Tendsto (fun i => ∫ σ, X i σ ∂μ i) m (𝓝 0) ↔
      Tendsto (fun i => ∫ σ, average (A i) (rim (A i)) (X i) σ ∂μ i) m (𝓝 0))

theorem ExteriorStable.of_law (h : ∀ᶠ i in l, ExteriorLaw (A i) (E i) (μ i)) :
    ExteriorStable l A E μ := by
  intro m hm X hx hd
  exact tendsto_congr' ((h.filter_mono hm).mono fun i hi => hi _ (hx i) (hd i))

theorem Dominates.expand (h : Dominates l (InteriorTable A E) μ ν)
    (hn : Tendsto N l atTop) (hμ : ExteriorStable l A E μ) (hν : ExteriorStable l A E ν) :
    Dominates l E μ ν := by
  refine Dominates.of_limits hn ?_
  intro U hu X hx hd ht
  exact (hν _ hu X hx hd).mpr ((h.mono_filter hu).transfer
    (fun i => average_valid _ _ (hx i)) (fun i => average_scope _ _ (hd i))
    ((hμ _ hu X hx hd).mp ht))

variable [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  {V : ι → Γ → ProbabilityMeasure Spin}

theorem mix_zero_iff (w : ProbabilityMeasure Γ) {X : ι → Reading} (hx : ∀ i, Valid (X i)) :
    Tendsto (fun i => ∫ σ, X i σ ∂mix w (V i)) l (𝓝 0) ↔
      ∀ k, 0 < w.toMeasure.real {k} →
        Tendsto (fun i => ∫ σ, X i σ ∂(V i k).toMeasure) l (𝓝 0) := by
  constructor
  · intro h k hp
    exact (mix_member (D := fun _ => Set.univ) V hp).transfer hx
      (fun i _ _ he => congrArg (X i) (funext fun x => he x trivial)) h
  intro h
  simp_rw [mix_integral w _ (hx _)]
  have hh (k) : Tendsto (fun i => w.toMeasure.real {k} * ∫ σ, X i σ ∂(V i k).toMeasure)
      l (𝓝 0) := by
    rcases measureReal_nonneg (μ := w.toMeasure) (s := {k}) |>.eq_or_lt with he | hp
    · simp only [← he,zero_mul]
      exact tendsto_const_nhds
    simpa only [mul_zero] using (h k hp).const_mul (w.toMeasure.real {k})
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (mix_summable w) hh
    (.of_forall fun i => mix_bound w (V i) (hx i))

theorem ExteriorStable.mixture (w : ProbabilityMeasure Γ)
    (h : ∀ k, ExteriorStable l A E (fun i => (V i k).toMeasure)) :
    ExteriorStable l A E (fun i => mix w (V i)) := by
  intro m hm X hx hd
  rw [mix_zero_iff w hx,mix_zero_iff w (fun i => average_valid _ _ (hx i))]
  exact forall_congr' fun k => imp_congr_right fun _ => h k m hm X hx hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
