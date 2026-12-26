module

public import ONModel3D.StatisticalMechanics.Cylinder.High.Graph
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Gibbs
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Speed

/-! The finite periodic distance and the posterior Ising covariance input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open High
open Direction (north)
open Stiffness.Mark (along vectors signMean spinAction)
open Filter
open scoped InnerProductSpace

variable {N L b d : ℕ+} {β ρ m δ h : ℝ}

def separation (z : Torus L b d) :=
  max z.1.valMinAbs.natAbs (max z.2.1.valMinAbs.natAbs z.2.2.valMinAbs.natAbs)

def covariance {V : Type} [Fintype V] [DecidableEq V] (A : V → V → ℝ) (f a : V → ℝ) (x y : V) :=
  |signMean A f (fun s => (s x : ℤ) * ((s y : ℤ) : ℝ)) a -
    signMean A f (fun s => ((s x : ℤ) : ℝ)) a * signMean A f (fun s => ((s y : ℤ) : ℝ)) a|

def Posterior (N : ℕ+) (β : ℝ) (s : ℕ+ → ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ P : ℕ, ∀ᶠ L in Shape.widths,
    ∀ b d : ℕ+, (b = L ∨ b = 2*L) → (d = L ∨ d = 2*L) →
    ∀ v : SpinSpace N, ‖v‖ = 1 → (1:ℝ)/2 ≤ ⟪v, (north N).val⟫_ℝ →
    ∀ x y : Torus L b d, (L.val : ℝ)^α ≤ (separation (y-x) : ℝ) →
      let A := High.J β (High.box L b d)
      let H := fun _ : Torus L b d => s L • (north N).val
      (L.val : ℝ)^P * LeeYang.mean (spinAction A H) (fun σ =>
        covariance A (along v H) (fun i => |along v (vectors σ) i|) x y) ≤ 1

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
