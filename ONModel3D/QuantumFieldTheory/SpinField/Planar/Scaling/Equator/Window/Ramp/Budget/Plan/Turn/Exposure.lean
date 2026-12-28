module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Density

/-! The trial strengths and lattice scales appearing in the two
off-diagonal sums of previously stopped magnetic windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset MeasureTheory Scale StatisticalMechanics
open NonGaussian.Threshold (axial)
open Budget.Geometry (location)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N)
    {U : Finset Site}

def past (ω : t.Ω U) (z : t.Stops U) (i : ℕ) (b : ↥(t.B U)) :=
  (t.nearby ω z 0 b (t.height (i+1))).filter fun a => a ≠ b ∧ (z a).val < i

def strength (u : ℕ) := trialWeight ν t.r N t.α (step t.J) (t.height u)

def reach (ω : t.Ω U) (z : t.Stops U) (a b : ↥(t.B U)) :=
  max (max (t.length (z a).val) (t.length (z b).val))
    ⌊dist (location t.r ω a) (location t.r ω b)⌋₊

def boundaryFee (ω : t.Ω U) (z : t.Stops U) (i : ℕ) (b : ↥(t.B U)) :=
  ∑ a ∈ t.past ω z i b,
    (t.strength (z a).val)^2 * axial ν (max 1 (radius t.r N (t.height i - t.σ)))

def pairFee (ω : t.Ω U) (z : t.Stops U) (i : ℕ) (b : ↥(t.B U)) :=
  ∑ a ∈ t.past ω z i b, ∑ c ∈ (t.past ω z i b).erase a,
    (t.strength (z a).val * t.strength (z c).val * axial ν (t.reach ω z a c))^2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
