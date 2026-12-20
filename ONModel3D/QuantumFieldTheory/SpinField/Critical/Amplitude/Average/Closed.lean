module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Average.Constraints

/-! A single finite aligned update need not satisfy the constraints at
all sites. It suffices to verify each fixed test eventually. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology InnerProductSpace

open Activation (Record pr continuous_pr)

namespace AlignedConstraints

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {μ κ : ProbabilityMeasure (SpinConfiguration N)}
    {b : Site → ℝ}

theorem continuous_reading (i : Fin N) (x : Site) :
    Continuous fun τ => (square i τ x).val :=
  continuous_subtypeVal.comp ((continuous_apply x).comp (continuous_square i))

theorem of_eventually {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → ProbabilityMeasure (SpinConfiguration N)} (hu : Tendsto u l (𝓝 κ))
    (hp : ∀ H : C(Record i j,ℝ), ∀ᶠ n in l,
      (∫ τ, H (pr i j τ) ∂(u n).toMeasure) = ∫ τ, H (pr i j τ) ∂μ.toMeasure)
    (hl : ∀ x : Site, ∀ᶠ n in l, b x ≤ ∫ τ, (square i τ x).val ∂(u n).toMeasure)
    (hs : ∀ (r : ℕ) (F : SpinConfiguration N → ℝ), Continuous F → (∀ σ, 0 ≤ F σ) →
      DependsOn F (box (r+1) : Set Site) → ∀ᶠ n in l,
        (∫ σ, F σ ∂(u n).toMeasure) ≤ Real.exp (248 * |β| * ((box (r+1) \ box r).card : ℝ)) *
          ∫ σ, F σ ∂μ.toMeasure) :
    AlignedConstraints i j β μ b κ := by
  have he (F : SpinConfiguration N → ℝ) (hc : Continuous F) :
      Tendsto (fun n => ∫ σ, F σ ∂(u n).toMeasure) l (𝓝 (∫ σ, F σ ∂κ.toMeasure)) :=
    ((ProbabilityMeasure.continuous_integral_continuousMap
      (⟨F,hc⟩ : C(SpinConfiguration N,ℝ))).tendsto κ).comp hu
  constructor
  · intro H
    exact tendsto_nhds_unique ((he _ (H.continuous.comp (continuous_pr i j))).congr' (hp H))
      tendsto_const_nhds
  · intro x
    exact ge_of_tendsto (he _ (continuous_reading i x)) (hl x)
  · intro r F hc hn hd
    exact le_of_tendsto (he F hc) (hs r F hc hn hd)

theorem of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → ProbabilityMeasure (SpinConfiguration N)} (hu : Tendsto u l (𝓝 κ))
    (h : ∀ᶠ n in l, AlignedConstraints i j β μ b (u n)) :
    AlignedConstraints i j β μ b κ :=
  of_eventually hu (fun H => h.mono fun _ hn => hn.projection H)
    (fun x => h.mono fun _ hn => hn.lower x)
    (fun r F hc hp hd => h.mono fun _ hn => hn.surface r F hc hp hd)

theorem closed (i j : Fin N) (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N))
    (b : Site → ℝ) : IsClosed {κ | AlignedConstraints i j β μ b κ} := by
  apply isClosed_of_closure_subset
  intro κ hk
  have hn := mem_closure_iff_nhdsWithin_neBot.mp hk
  exact of_tendsto (l := 𝓝[{ν | AlignedConstraints i j β μ b ν}] κ) (u := id)
    continuous_id.continuousWithinAt self_mem_nhdsWithin

end AlignedConstraints

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
