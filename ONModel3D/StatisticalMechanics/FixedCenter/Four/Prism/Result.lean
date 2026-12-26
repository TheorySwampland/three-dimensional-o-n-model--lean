module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Prism.Weight
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer.Fourth
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Ready

/-! The finite-graph radial and harmonic hypotheses on a periodic
prism. The pressure cutoff is uniform over all pairs of disjoint planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Prism

open Filter MeasureTheory LeeYang PhaseDiagram
open Four.Stream (Graph)
open Large (prismMap action uniform side torusGain)
open Moderate.Coupling (Distinct)
open scoped Topology

variable {N : ℕ+} {a b c d i j : Fin N} {β t Δ : ℝ} {m n M : ℕ}

theorem control [NeZero n] [NeZero M] (hβ : 0 < β) (hd : Distinct a b c d)
    (hn : Even n) (ht : 0 ≤ t) (ht' : t ≤ 1) (hΔ : 0 < Δ)
    (hs : Endpoint.cost 1 * (m*Δ) ≤ 1/(16*β)) (hm : (m:ℝ)*Δ ≤ Buffer.threshold β)
    (e : Edge n M) :
    Radial.Control (graph hβ hd n M) (fun a => t * uniform a) m Δ e where
  ht i := (twist ht i).trans ht'
  size := hΔ
  short := hs
  bound := Buffer.integrable_bound hβ hΔ hm
  inserts := inserts hβ hd hn t e

theorem eventually_ready (hN : 8 ≤ N.val) (hβ : 0 < β)
    (hp : Four.PressureBound β i j) (hij : i ≠ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop, ∀ᶠ l in atTop,
      ∀ a b c d : Fin N, ∀ hd : Distinct a b c d,
        Word.Ready (graph hβ hd (side l) (side k)) t C := by
  obtain ⟨C, hC, h⟩ := Word.eventually_ready hN hβ hp hij
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with t ht
  filter_upwards [ht] with k hk
  filter_upwards [hk] with l hl a b c d hd
  exact hl (graph hβ hd (side l) (side k)) rfl (H_eq hβ hd)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Prism
end
