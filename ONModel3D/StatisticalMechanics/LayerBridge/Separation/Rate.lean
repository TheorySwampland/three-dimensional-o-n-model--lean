module

public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Diagonal
public import ONModel3D.StatisticalMechanics.LayerBridge.Rim
import Mathlib.Tactic.Linarith

/-! The side-wall limit is taken at fixed separation. The two
product references may be different, os/vector/bridge.md, lines 97–118. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open Filter MeasureTheory
open scoped Topology

open Prism LayerChain

variable {N : ℕ+} {k : Fin 3} {β : ℝ} {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)}
variable {B : Finset Site} {i j l : ℤ}

/-- The product comparisons for the joint densities, together with the
reverse entropy bound for the lower reference. A single separation is
chosen before the square grows. -/
def Products (β : ℝ) (k : Fin 3) (μ : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℕ, ∀ᶠ L : ℕ in atTop,
    ∃ (t : ℤ) (D : Rows μ k (face k L) t (t+1+r) (t+(2*r:ℕ)+2)),
      Nonempty (Comparison β D (ε * (face k L).card) (ε * (face k L).card))

theorem tendsto_wall (β : ℝ) (k : Fin 3) (r : ℕ) :
    Tendsto (fun L => wallCost β k L r / (face k L).card) atTop (𝓝 0) := by
  simpa only [wallCost,mul_div_assoc,mul_zero] using
    (tendsto_rim_div_area k).const_mul (12 * |β| * ((2*r+1:ℕ):ℝ))

theorem Products.reverseRate (h : Products β k μ) (hβ : 0 ≤ β)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) : ReverseRate k hβ μ := by
  intro ε hε
  have hp : 0 < ε/6 := by positivity
  obtain ⟨r,hr⟩ := h _ hp
  refine ⟨r,?_⟩
  filter_upwards [hr,(tendsto_wall β k r).eventually (gt_mem_nhds hp)] with L hL h₀
  obtain ⟨t,D,⟨hD⟩⟩ := hL
  refine (hD.bound hβ ht hg).trans ?_
  have hl := (div_lt_iff₀ (area_pos k L)).mp h₀
  linarith only [hl]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
