module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess.Support
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance.Average
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation.Law
import Mathlib.Tactic

/-! The left-node law along the rotated orbit, and the drop in the
snapshot gain across a quarter-turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Orbit

open MeasureTheory Finset Real Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} {m n : ℕ} {b C R Y A B : ℝ}

def scene (G : Graph N V E) (θ : ℝ) (ν : Measure (World N V E m)) (j : Fin m) :=
  (ν.map (Rotation.world G θ)).map (fun ω => now ω j.val)

variable [Fintype V] [Fintype E]

def drop (G : Graph N V E) (u : E → ℝ) (b : ℝ) (ν : Measure (World N V E (2*n)))
    (j : Fin (2*n)) :=
  (∫ ω, G.gain u (Ito.time b n j.val) (now ω j.val) ∂ν) -
    ∫ ω, G.gain u (Ito.time b n j.val) (now ω j.val) ∂ν.map (Rotation.world G (π/2))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Orbit
end
