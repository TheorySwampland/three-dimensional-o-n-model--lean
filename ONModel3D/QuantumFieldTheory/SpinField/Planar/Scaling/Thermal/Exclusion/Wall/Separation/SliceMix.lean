module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Reassemble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.CutSide

/-! A single common charge classifier turns both one-sided
unlabelled comparisons into comparisons on every fixed level. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory
open scoped Topology

variable {Γ ι : Type*} [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  {l : Filter ι} {E D G J A B : ι → Set Site} {N : ι → ℕ}
  {w : ProbabilityMeasure Γ} {V : ι → Γ → ProbabilityMeasure Spin}
  {q : ι → Spin → Γ} {k : Γ} {μ : ι → Measure Spin}

theorem slice_mix (hn : Tendsto N l atTop) (hq : ∀ i, Measurable (q i))
    (hw : 0 < w.toMeasure.real {k})
    (ht : ∀ g, Sector l (fun i => (V i g).toMeasure) q g) :
    Mutual l E (fun i => (V i k).toMeasure)
      (fun i => (mix w (V i)).restrict {σ | q i σ = k}) := by
  constructor
  · refine Dominates.of_limits hn fun U hu X hx _ hz => ?_
    have hv := masked_mix w hq (k := k) (V := V)
      (fun g _ => Tendsto.mono_left (ht g) hu) hx hz
    exact hv.congr fun i => integral_indicator (hq i (measurableSet_singleton k))
  intro ε hε
  obtain ⟨δ,hδ,h₁⟩ := mix_member (D := fun _ => Set.univ) (l := l)
    V hw _ (half_pos hε)
  have h₂ := Tendsto.eventually_lt_const (half_pos hε) (ht k)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h₁,h₂] with i hi hi' X hx _ hX
  let C := {σ | q i σ = k}
  have he : MeasurableSet C := hq i (measurableSet_singleton k)
  have h₃ : (∫ σ in C, X σ ∂(V i k).toMeasure) < ε/2 := by
    rw [← integral_indicator he]
    have hd' : DependsOn (C.indicator X) Set.univ :=
      fun _ _ h => congrArg _ (funext fun x => h x trivial)
    exact hi _ (hx.mask he) hd' ((integral_indicator he).trans_lt hX)
  have h₄ : (∫ σ in Cᶜ, X σ ∂(V i k).toMeasure) < ε/2 := by
    change (V i k).toMeasure.real Cᶜ < ε/2 at hi'
    refine lt_of_le_of_lt ?_ hi'
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using
      integral_mono ((hx.int (V i k).toMeasure).integrableOn (s := Cᶜ))
        (integrable_const (1:ℝ)) (fun σ => (hx.2 σ).2)
  rw [← integral_add_compl he (hx.int _)]
  exact (add_lt_add h₃ h₄).trans_eq (add_halves ε)

theorem Mutual.slice (h : Mutual l E (fun i => mix w (V i)) μ)
    (hn : Tendsto N l atTop) (hq : ∀ i, Measurable (q i))
    (hd : ∀ᶠ i in l, DependsOn (q i) (E i)) (hw : 0 < w.toMeasure.real {k})
    (ht : ∀ g, Sector l (fun i => (V i g).toMeasure) q g) :
    Mutual l E (fun i => (V i k).toMeasure)
      (fun i => (μ i).restrict {σ | q i σ = k}) :=
  (slice_mix hn hq hw ht).trans (h.mask (level_reads hq hd k))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
