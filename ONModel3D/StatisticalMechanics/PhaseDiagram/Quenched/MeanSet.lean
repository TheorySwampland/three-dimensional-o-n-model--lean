module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.UniformMean
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.ClosedZero
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.ZeroFace
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.ErgodicBox
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Point

/-! Compact sets selected by one-site averages, continuity/marginal.md,
lines 45–59. The compact set with a prescribed mean profile is a face.
The set with the state's own mean contains every ergodic Gibbs state.
Neither assertion assumes compactness of the ergodic laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Quenched

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

def originMean (μ : ProbabilityMeasure (SpinConfiguration N)) (W : C(Spin N,ℝ)) : ℝ :=
  ∫ σ, W (σ 0) ∂μ.toMeasure

theorem continuous_originMean (W : C(Spin N,ℝ)) :
    Continuous (fun μ => originMean μ W) :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨fun σ => W (σ 0), W.continuous.comp (continuous_apply 0)⟩ :
      C(SpinConfiguration N,ℝ))

def meanSet (β : ℝ) (m : ProbabilityMeasure (SpinConfiguration N) → C(Spin N,ℝ) → ℝ) :
    Set (ProbabilityMeasure (SpinConfiguration N)) :=
  {ν | IsTranslationInvariant ν ∧ IsGibbsState β ν ∧
    ∀ W : C(Spin N,ℝ), Tendsto (fun a => meanError W (m ν W) a ν) atTop (𝓝 0)}

theorem isCompact_meanSet (hβ : 0 < β)
    {m : ProbabilityMeasure (SpinConfiguration N) → C(Spin N,ℝ) → ℝ}
    (hm : ∀ W, Continuous (fun ν => m ν W)) : IsCompact (meanSet β m) := by
  let S := {ν : ProbabilityMeasure (SpinConfiguration N) |
    IsTranslationInvariant ν ∧ IsGibbsState β ν}
  let F := fun (W : C(Spin N,ℝ)) (a : ℕ) ν => meanError W (m ν W) a ν
  have hc (W : C(Spin N,ℝ)) (a : ℕ) : Continuous (F W a) :=
    (continuous_meanError W.continuous a).comp (f := fun ν => (m ν W,ν))
      ((hm W).prodMk continuous_id)
  have hs : IsClosed S := (isCompact_stationary_gibbs N β).isClosed
  have hz (W : C(Spin N,ℝ)) :
      IsClosed {ν | ν ∈ S ∧ Tendsto (fun a => F W a ν) atTop (𝓝 0)} := by
    refine isClosed_zero_limit hs (hc W) fun ε hε => ?_
    filter_upwards [uniform_mean_cauchy hβ W.continuous hε] with a ha
    filter_upwards [ha] with r hr ν hν
    exact hr ν hν.1 hν.2 _
  have he : meanSet β m =
      S ∩ ⋂ W : C(Spin N,ℝ), {ν | ν ∈ S ∧ Tendsto (fun a => F W a ν) atTop (𝓝 0)} := by
    ext ν
    rw [Set.mem_inter_iff,Set.mem_iInter]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,fun W => ⟨⟨h.1,h.2.1⟩,h.2.2 W⟩⟩,
      fun h => ⟨h.1.1,h.1.2,fun W => (h.2 W).2⟩⟩
  rw [he]
  exact (hs.inter (isClosed_iInter hz)).isCompact

abbrev MeanState (N : ℕ+) (β : ℝ) := ↥(meanSet β (originMean (N := N)))

theorem compact_meanState (N : ℕ+) (hβ : 0 < β) : CompactSpace (MeanState N β) :=
  isCompact_iff_compactSpace.mp (isCompact_meanSet hβ continuous_originMean)

theorem mem_meanSet (h : IsErgodicGibbsState β μ) : μ ∈ meanSet β originMean :=
  ⟨h.2.1,h.1,fun W => tendsto_boxMean_of_ergodicGibbs h W.continuous⟩

theorem exists_representative (hβ : 0 < β) (ν : MeanState N β) :
    ∃ ρ : Length.Family N β, ∀ W : C(Spin N,ℝ), originMean ν.val W = originMean ρ.val W := by
  let S := meanSet β (fun _ => originMean ν.val)
  let F : C(Spin N,ℝ) → ℕ → C(SpinConfiguration N,ℝ) := fun W a =>
    ⟨fun σ => |boxMean a W σ - originMean ν.val W|,
      ((continuous_boxMean a W.continuous).sub continuous_const).abs⟩
  have hs : IsCompact S := isCompact_meanSet hβ (fun _ => continuous_const)
  have hn : S.Nonempty := ⟨ν.val,ν.property⟩
  obtain ⟨ρ,hρ,he⟩ := exists_ergodic_zero (β := β) F (fun _ _ _ => abs_nonneg _)
    S hs hn (fun _ => Iff.rfl)
  exact ⟨⟨ρ,he⟩,fun W => integral_eq_of_meanError_zero hρ.1 W.continuous (hρ.2.2 W)⟩

end Quenched

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
