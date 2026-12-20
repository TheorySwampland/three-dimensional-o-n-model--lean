module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Empirical

/-! Translate counts at surface scale, os/vector/surface.md, lines 66–88. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter
open scoped Topology

open MeasureTheory
open scoped Classical

variable {N : ℕ+} {β : ℝ}

def visits (L : ℕ) (μ : State N β) (S : Set (State N β)) : Finset Site :=
  (box L).filter fun x => moved x μ ∈ S

def Rare (S : Set (State N β)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, ∀ μ : State N β,
    ((visits L μ S).card : ℝ) ≤ ε * (L:ℝ)^2

theorem mem_visits {L : ℕ} {μ : State N β} {S : Set (State N β)} {x : Site} :
    x ∈ visits L μ S ↔ x ∈ box L ∧ moved x μ ∈ S :=
  Finset.mem_filter

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
