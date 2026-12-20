module

public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Measures
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Weak continuity of angular updates and separated-row test inequalities
at a fixed finite window, os/vector/bridge.md, line 61. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open Filter MeasureTheory Prism
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

variable {N : ℕ+} {i j : Fin N} {B D : Finset Site}

theorem AngleLaw.continuous_update (P : AngleLaw i j D) (hij : i ≠ j) :
    Continuous (P.update hij) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro F
  simp only [P.integral_update]
  exact ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_, (P.continuous_inner hij F).comp (Activation.continuous_pr i j)⟩ :
      C(SpinConfiguration N,ℝ))

theorem continuous_rowLaw (B : Finset Site) : Continuous (rowLaw (N := N) B) :=
  ProbabilityMeasure.continuous_map (continuous_pi fun i : ↥B => continuous_apply i.val)

open TopologicalSpace in
private theorem tendsto_prod {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [PseudoMetrizableSpace X] [PseudoMetrizableSpace Y]
    {l : Filter ι} {p : ι → ProbabilityMeasure X} {q : ι → ProbabilityMeasure Y}
    {m : ProbabilityMeasure X} {n : ProbabilityMeasure Y}
    (hp : Tendsto p l (𝓝 m)) (hq : Tendsto q l (𝓝 n)) :
    Tendsto (fun i => (p i).prod (q i)) l (𝓝 (m.prod n)) :=
  ((ProbabilityMeasure.continuous_prod (α := X) (β := Y)).tendsto (m,n)).comp
    (hp.prodMk_nhds hq)

private theorem tendsto_test {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [CompactSpace X] {l : Filter ι}
    {p : ι → ProbabilityMeasure X} {m : ProbabilityMeasure X}
    (hp : Tendsto p l (𝓝 m)) (F : C(X,ℝ)) :
    Tendsto (fun i => ∫ x, F x ∂(p i).toMeasure) l (𝓝 (∫ x, F x ∂m.toMeasure)) :=
  ((ProbabilityMeasure.continuous_integral_continuousMap F).tendsto m).comp hp

variable {ι : Type*} {l : Filter ι} [l.NeBot] {k : Fin 3} {a b c : ℤ} {E : ℝ}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {u v : ι → ProbabilityMeasure (SpinConfiguration N)}

theorem PairUpper.limit (hu : Tendsto u l (𝓝 μ)) (hv : Tendsto v l (𝓝 ν))
    (h : ∀ᶠ s in l, PairUpper k B a c (u s) (v s) E) : PairUpper k B a c μ ν E := by
  intro F hf
  let G : C(SpinConfiguration N,ℝ) :=
    ⟨fun σ => F (rowAt k B a σ, rowAt k B c σ),
      F.continuous.comp ((continuous_rowAt k B a).prodMk (continuous_rowAt k B c))⟩
  have hr := ((continuous_rowLaw B).tendsto ν).comp hv
  have hp := tendsto_prod hr hr
  exact le_of_tendsto_of_tendsto (tendsto_test hu G) ((tendsto_test hp F).const_mul (Real.exp E))
    (h.mono fun _ hs => hs F hf)

theorem TripleLower.limit (hu : Tendsto u l (𝓝 μ)) (hv : Tendsto v l (𝓝 ν))
    (h : ∀ᶠ s in l, TripleLower k B a b c (u s) (v s) E) : TripleLower k B a b c μ ν E := by
  intro F hf
  let G : C(SpinConfiguration N,ℝ) :=
    ⟨fun σ => F (rowAt k B a σ, rowAt k B b σ, rowAt k B c σ),
      F.continuous.comp ((continuous_rowAt k B a).prodMk
        ((continuous_rowAt k B b).prodMk (continuous_rowAt k B c)))⟩
  have hr := ((continuous_rowLaw B).tendsto ν).comp hv
  have ht := tendsto_prod hr (tendsto_prod hr hr)
  exact le_of_tendsto_of_tendsto ((tendsto_test ht F).const_mul (Real.exp (-E)))
    (tendsto_test hu G) (h.mono fun _ hs => hs F hf)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
