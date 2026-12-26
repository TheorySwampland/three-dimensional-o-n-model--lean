module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Exchange.Pair
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Prism.Result

/-! The finite-graph comparison required for the four-plane transfer.
The tilted pair is carried by the first layer of the graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Final

open Filter MeasureTheory LeeYang PhaseDiagram
open Four.Stream (Graph)
open Large (prismMap uniform side torusGain)
open Moderate.Coupling (Distinct)
open Five.Closure (p slack scale)
open Five.Exchange (Cost)
open scoped Topology

variable {N : ℕ+} {a b c d i j : Fin N} {β t Δ : ℝ} {m n M l : ℕ}

def Local (A : Cost N (6*β)) : Prop :=
  ∀ W : ℝ, 0 < W → ∃ T₀ : ℝ, 0 < T₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ t : ℝ, 0 < t → t < T₀ → ∀ l : ℕ, scale l t ≤ 1 →
      ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Nonempty V]
        (G : Graph N V E) (v : E → ℝ),
        G.β = β → Fill.Degree G → Fintype.card E = 3 * Fintype.card V →
        Five.Network G.u G.v (fun _ => β) (6*β) → (∀ e, |v e| ≤ t) →
        (∀ (m : ℕ) (Δ : ℝ), 0 < Δ → Endpoint.cost 1 * (m*Δ) ≤ 1/(16*β) →
          (m:ℝ)*Δ ≤ Buffer.threshold β → ∀ e, Radial.Control G v m Δ e) →
        Word.Ready G t W →
        Exchange.Pair A G.u G.v (fun _ => β) v l t
          (slack * Tilted.gain G (fun e => 2*(2^l * v e)) +
            C*t^Four.Closure.power*Fintype.card V) G.c G.d G.a G.b

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Final
end
