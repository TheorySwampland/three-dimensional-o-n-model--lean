module

public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Level
public import ONModel3D.StatisticalMechanics.Cylinder.Character.Action
import Mathlib.Tactic

/-! The internal group action descends to every momentum block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy

open Spectral (level)

variable {N L : ℕ+} {β b E : ℝ} {p : Option Momentum}

/- The iterated submodule has a direct additive monoid instance and one
coming from the normed group of the level. Give the inherited normed
instances explicitly so both elaborations use the same ambient level. -/
abbrev blockNormedGroup (N L : ℕ+) (β b E : ℝ) (p : Option Momentum) :
    NormedAddCommGroup (block N L β b E p) :=
  Submodule.normedAddCommGroup (E := level N L β b E) (block N L β b E p)

attribute [instance] blockNormedGroup

abbrev blockNormedSpace (N L : ℕ+) (β b E : ℝ) (p : Option Momentum) :
    NormedSpace ℂ (block N L β b E p) :=
  Submodule.normedSpace (𝕜 := ℂ) (E := level N L β b E) (block N L β b E p)

attribute [instance] blockNormedSpace

theorem action_mem (g : GroupO N) {v : level N L β b E}
    (h : v ∈ block N L β b E p) :
    Character.action N L β b E g v ∈ block N L β b E p :=
  mem_block.mpr (momentum_turn g⁻¹ (mem_block.mp h))

def restricted (N L : ℕ+) (β b E : ℝ) (p : Option Momentum) :
    Representation ℂ (GroupO N) (block N L β b E p) :=
  (Character.action N L β b E).subrepresentation _ fun g _ hv => action_mem g hv

theorem restricted_apply (g : GroupO N) (v : block N L β b E p) :
    (restricted N L β b E p g v).val = Character.action N L β b E g v.val := rfl

theorem continuous_restricted (v : block N L β b E p) :
    Continuous fun g => restricted N L β b E p g v :=
  continuous_induced_rng.mpr (Character.continuous_action v.val)

theorem action_pull (g : GroupO N) (y : Square L) (v : level N L β b E) :
    Character.action N L β b E g (pull N L β b E y v) =
      pull N L β b E y (Character.action N L β b E g v) := rfl

theorem pull_commute (N L : ℕ+) (β b E : ℝ) (y : Square L) (g : GroupO N) :
    pull N L β b E y * Character.action N L β b E g =
      Character.action N L β b E g * pull N L β b E y :=
  LinearMap.ext fun v => (action_pull g y v).symm

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy
end
