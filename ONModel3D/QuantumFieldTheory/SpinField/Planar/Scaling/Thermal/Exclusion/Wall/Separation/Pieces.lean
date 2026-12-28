module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Countable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Forget

/-! A planar charge read under the countable mixture stays tight
whenever each fixed insertion concentrates on its own label. Thus a
comparison on that plane controls the whole unlabelled law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory
open scoped Topology Classical

variable {Γ ι : Type*} [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  {l : Filter ι} {q : ι → Spin → Γ} {E D : ι → Set Site} {N : ι → ℕ}
  {V : ι → Γ → ProbabilityMeasure Spin} {μ : ι → Measure Spin}

theorem TightUnder.mix (w : ProbabilityMeasure Γ) (hq : ∀ i, Measurable (q i))
    (h : ∀ k, Tendsto (fun i => (V i k).toMeasure.real {σ | q i σ ≠ k}) l (𝓝 0)) :
    TightUnder l (fun i => Patch.mix w (V i)) q := by
  have hs := integral_countable (integrable_const (μ := w.toMeasure) (1 : ℝ))
  simp only [integral_const,probReal_univ,smul_eq_mul,mul_one] at hs
  have ht := (mix_summable w).hasSum
  rw [← hs] at ht
  intro ε hε
  obtain ⟨s,h₁⟩ := (ht.eventually_const_lt (sub_lt_self (1:ℝ) hε)).exists
  have hh (k) := (h k).const_mul (w.toMeasure.real {k})
  have hu (k) : Tendsto
      (fun i => w.toMeasure.real {k} * (V i k).toMeasure.real {σ | q i σ = k}) l
      (𝓝 (w.toMeasure.real {k})) := by
    have hv := (tendsto_const_nhds (x := w.toMeasure.real {k})).sub (hh k)
    rw [mul_zero,sub_zero] at hv
    refine hv.congr fun i => ?_
    change _ - _ * (V i k).toMeasure.real {σ | q i σ = k}ᶜ = _
    rw [probReal_compl_eq_one_sub (show MeasurableSet {σ | q i σ = k} from hq i (measurableSet_singleton k))]
    ring
  refine ⟨s,?_⟩
  filter_upwards [(tendsto_finsetSum s fun k _ => hu k).eventually_const_lt h₁] with i hi
  let C := {σ | q i σ ∈ s}
  have hc : MeasurableSet C := hq i s.measurableSet
  have hx : Valid (C.indicator (1 : Reading)) := (show Valid (1 : Reading) from
    ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩).mask hc
  have he : 1 - ε < (Patch.mix w (V i)).real C := by
    rw [← integral_indicator_one hc,mix_integral _ _ hx]
    have hz := (mix_summable w).of_norm_bounded (mix_bound w (V i) hx)
    refine hi.trans_le ((Finset.sum_le_sum ?_).trans (hz.sum_le_tsum s ?_))
    · intro k hk
      rw [integral_indicator_one hc]
      exact mul_le_mul_of_nonneg_left (measureReal_mono
        (fun σ (h' : q i σ = k) => show q i σ ∈ s from h'.symm ▸ hk) (measure_ne_top _ _))
        measureReal_nonneg
    exact fun k _ => mul_nonneg measureReal_nonneg (integral_nonneg fun σ => (hx.2 σ).1)
  change (Patch.mix w (V i)).real Cᶜ < ε
  rw [probReal_compl_eq_one_sub hc]
  linarith only [he]

omit [Countable Γ] in
theorem label_of_restriction (hq : ∀ i, Measurable (q i))
    (hd : ∀ᶠ i in l, DependsOn (q i) (D i)) {k : Γ}
    (ha : Dominates l D (fun i => (μ i).restrict {σ | q i σ = k})
      (fun i => (V i k).toMeasure)) :
    Tendsto (fun i => (V i k).toMeasure.real {σ | q i σ ≠ k}) l (𝓝 0) := by
  have hm (i) : MeasurableSet {σ | q i σ ≠ k} := (hq i (measurableSet_singleton k)).compl
  refine ha.events (hd.mono fun i hi => ⟨hm i,fun σ τ he => ?_⟩) ?_
  · change q i σ ≠ k ↔ q i τ ≠ k
    rw [hi he]
  refine tendsto_const_nhds.congr fun i => ?_
  rw [measureReal_restrict_apply (hm i)]
  change 0 = (μ i).real ({σ | q i σ = k}ᶜ ∩ {σ | q i σ = k})
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
