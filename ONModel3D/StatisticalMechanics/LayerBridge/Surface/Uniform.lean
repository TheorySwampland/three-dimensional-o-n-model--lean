module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Compare
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Convergence

/-! Uniform comparison with a pure reference for every height and pair
of Gibbs states, os/vector/surface.md, lines 42–52. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram LayerChain

variable {N : ℕ+} {β : ℝ} {k : Fin 3}
    {u v : ℕ → State N β} {π : ProbabilityMeasure (State N β × State N β)}
    {ρ : State N β}

theorem uniform_charge (hp : IsPureGibbsState β ρ.val) (ht : IsTranslationInvariant ρ.val)
    (hu : ∀ ν, IsGibbsState β ν →
      (∀ j : Fin 3, j ≠ k → translate (Pi.single j 1) ν = ν) → ν = ρ.val) (hβ : 0 ≤ β) (r : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in atTop, ∀ (t : ℤ) (μ ν : State N β), charge k (face k L) hβ r t μ.val ν.val ≤
      charge k (face k L) hβ r 0 ρ.val ρ.val + ε * (face k L).card := by
  have hf (b : ℕ) : Continuous fun z : State N β × State N β =>
      charge k (face k b) hβ r 0 z.1.val z.2.val :=
    (continuous_charge N k (face k b) hβ r 0).comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd))
  have h := compare_charge k hβ r ρ.val ht (fun b _ hδ => average_uniform hp hu (hf b) hδ) he
  filter_upwards [h] with L hL t μ ν
  rw [charge_offset k _ hβ r t]
  exact hL (moved (Pi.single k t) μ) (moved (Pi.single k t) ν)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
