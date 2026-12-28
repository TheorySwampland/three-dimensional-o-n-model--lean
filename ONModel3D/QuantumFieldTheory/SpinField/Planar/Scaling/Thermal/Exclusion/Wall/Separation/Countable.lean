module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Mutual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Expand

/-! Reassemble countably many sector comparisons. The only global
condition is tightness of the observed charge under the target law. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory
open scoped Topology Classical

variable {ι Γ : Type*} {l : Filter ι} {μ ν : ι → Measure Spin}
  {q : ι → Spin → Γ} {E D : ι → Set Site} {N : ι → ℕ}

def TightUnder (l : Filter ι) (μ : ι → Measure Spin) (q : ι → Spin → Γ) : Prop :=
  ∀ ε > (0:ℝ), ∃ s : Finset Γ, ∀ᶠ i in l, (μ i).real {σ | q i σ ∉ s} < ε

variable [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

theorem TightUnder.transfer (ht : TightUnder l μ q) (hd : Dominates l D μ ν)
    (hq : ∀ i, Measurable (q i)) (hs : ∀ᶠ i in l, DependsOn (q i) (D i)) :
    TightUnder l ν q := by
  intro ε hε
  obtain ⟨δ,hδ,h₁⟩ := hd _ hε
  obtain ⟨s,h₂⟩ := ht _ hδ
  refine ⟨s,?_⟩
  filter_upwards [h₁,h₂,hs] with i hi hi' hu
  have he : Reads (D i) {σ | q i σ ∉ s} := by
    refine ⟨(hq i s.measurableSet).compl,fun σ τ h => ?_⟩
    change q i σ ∉ s ↔ q i τ ∉ s
    rw [hu h]
  rw [← integral_indicator_one he.1]
  have hv : Valid (fun _ => (1:ℝ)) := ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  exact hi _ (hv.mask he.1) (he.indicator (fun _ _ _ => rfl))
    ((integral_indicator_one he.1).trans_lt hi')

private theorem sum_levels {μ : Measure Spin} [IsFiniteMeasure μ] {q : Spin → Γ}
    (hq : Measurable q) (s : Finset Γ) {X : Reading} (hx : Valid X) :
    (∫ σ, X σ ∂μ) ≤ (∑ k ∈ s, ∫ σ in {σ | q σ = k}, X σ ∂μ) +
      μ.real {σ | q σ ∉ s} := by
  let F := fun k => {σ | q σ = k}.indicator X
  let L := {σ | q σ ∉ s}
  have hm (k) : MeasurableSet {σ | q σ = k} := hq (measurableSet_singleton k)
  have hl : MeasurableSet L := (hq s.measurableSet).compl
  have hi (k) (_ : k ∈ s) : Integrable (F k) μ := (hx.int _).indicator (hm k)
  have he (k) : (∫ σ in {σ | q σ = k}, X σ ∂μ) = ∫ σ, F k σ ∂μ :=
    (integral_indicator (hm k)).symm
  have hm' : Integrable (L.indicator (1 : Reading)) μ := (integrable_const _).indicator hl
  simp_rw [he]
  rw [← integral_finsetSum s hi,← integral_indicator_one hl,
    ← integral_add (integrable_finsetSum s hi) hm']
  refine integral_mono (hx.int μ) ((integrable_finsetSum s hi).add
    hm') fun σ => ?_
  change X σ ≤ (∑ k ∈ s, F k σ) + L.indicator (fun _ => (1:ℝ)) σ
  have hv (k) (_ : k ∈ s) : 0 ≤ F k σ := ((hx.mask (hm k)).2 σ).1
  by_cases hσ : q σ ∈ s
  · rw [Set.indicator_of_notMem (show σ ∉ L from fun h => h hσ),add_zero]
    exact (Set.indicator_of_mem (show σ ∈ {τ | q τ = q σ} from rfl) X).ge.trans
      (Finset.single_le_sum (f := fun k => F k σ) hv hσ)
  rw [Set.indicator_of_mem (show σ ∈ L from hσ)]
  exact (hx.2 σ).2.trans (le_add_of_nonneg_left (Finset.sum_nonneg hv))

theorem TightUnder.assemble [∀ i, IsFiniteMeasure (ν i)]
    (ht : TightUnder l ν q) (hn : Tendsto N l atTop) (hq : ∀ i, Measurable (q i))
    (hs : ∀ k, Dominates l E μ (fun i => (ν i).restrict {σ | q i σ = k})) :
    Dominates l E μ ν := by
  refine Dominates.of_limits hn ?_
  intro U hu X hx hd hz
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨s,h₁⟩ := ht _ (half_pos hε)
  have h₂ := tendsto_finsetSum s (fun k _ => ((hs k).mono_filter hu).transfer hx hd hz)
  rw [Finset.sum_const_zero] at h₂
  filter_upwards [h₁.filter_mono hu,h₂.eventually_lt_const (half_pos hε)] with i hi hi'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun σ => ((hx i).2 σ).1)]
  exact (sum_levels (hq i) s (hx i)).trans_lt ((add_lt_add hi' hi).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
