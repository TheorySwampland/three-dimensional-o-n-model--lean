module

public import ONModel3D.StatisticalMechanics.CenterKernel.Budget
public import ONModel3D.StatisticalMechanics.CenterKernel.Scale
public import ONModel3D.StatisticalMechanics.CenterKernel.Length
import Mathlib.Tactic.Linarith

/-! Squared Euclidean transport for every sufficiently long interior
strip, in particular on the prescribed macroscopic interval. This is
center-kernel/rigid.md (3) via latent.md, lines 48–63, for all β > 0. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {B D S U V Γ : Finset Site}
    {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)}

variable {δ : ℝ} {a b j₀ : ℕ}

def Comparison.transport (c : Comparison N) (a b : ℕ) : ℝ :=
  transportSq (c.band a b) c.left c.right

theorem transport_long (hβ : 0 < β) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ c : Comparison N, c.β = β → ∀ j₀ a b : ℕ, 1 ≤ j₀ →
      j₀ ≤ a → a ≤ b → b+1 ≤ c.L → b-a = n → δ ≤ c.gap j₀ →
        δ^4 / (4*β) * n * Real.log n ≤ c.transport a b := by
  filter_upwards [length_bound hδ hβ] with n hL c he j₀ a b hj ha hab hb hlen ht
  subst β
  refine le_transportSq fun π hπ => hL.2 _ ?_
  simpa only [hlen] using c.budget hβ hj ha hab hb hδ ht hπ hL.1

theorem transport_macro (hβ : 0 < β) (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ c : Comparison N, c.β = β → c.L = L →
      ∀ j₀ a b : ℕ, 1 ≤ j₀ → j₀ ≤ a → a ≤ b → b+1 ≤ L →
        (L:ℝ)/16 ≤ ((b-a:ℕ):ℝ) → δ ≤ c.gap j₀ →
          δ^4 / (64*β) * L * Real.log (2*L) ≤ c.transport a b := by
  filter_upwards [eventually_scale hδ] with L hL c hβ' hl j₀ a b hj ha hab hb hq ht
  subst β
  have hpos : 0 < Real.log (2*(L:ℝ))/2 := half_pos (Real.log_pos (by linarith only [hL.1]))
  refine le_transportSq fun π hπ => transport_algebra hδ hβ hL.1 hq hL.2.1 ?_
  rw [← exp_half_log (zero_lt_one.trans_le hL.1)]
  exact c.budget hβ hj ha hab (hl.symm ▸ hb) hδ ht hπ hpos

theorem transport_lower (hβ : 0 < β) (hδ : 0 < δ) (hj : 1 ≤ j₀) :
    ∀ᶠ L : ℕ in atTop, ∀ c : Comparison N, c.β = β → c.L = L → δ ≤ c.gap j₀ →
      δ^4 / (64*β) * L * Real.log (2*L) ≤ c.transport (L/8) (L/4) := by
  filter_upwards [transport_macro (N := N) hβ hδ, eventually_scale hδ, eventually_ge_atTop (8*j₀)]
    with L hp hl hm c hβ' he hg
  exact hp c hβ' he j₀ _ _ hj (show j₀ ≤ L/8 by omega) (by omega)
    hl.2.2.2.1 hl.2.2.2.2 hg

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
