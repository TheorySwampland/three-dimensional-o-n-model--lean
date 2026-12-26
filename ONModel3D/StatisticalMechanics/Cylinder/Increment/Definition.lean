module

public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Average
public import ONModel3D.StatisticalMechanics.Cylinder.Bulk.Result

/-! Time correlations on a vacuum cylinder and the finite cosine test
form of the transverse time-band bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

def corr (N L : ℕ+) (β : ℝ) (x : Square L) (n : ℕ) : ℝ :=
  if n = 0 then
    ∫ s, ⟪(s 0).val, (s x).val⟫_ℝ ∂Stationary.law N L β
  else
    ∫ z, ⟪(z.1 0).val, (z.2 x).val⟫_ℝ ∂Stationary.pair N L β n

def radius (x : Square L) : ℕ :=
  max (min (x 0).val (L.val - (x 0).val)) (min (x 1).val (L.val - (x 1).val))

def wave (a : ℕ →₀ ℝ) (θ : ℝ) :=
  a.sum fun n r => r * Real.cos (n * θ)

def read (N L : ℕ+) (β : ℝ) (x : Square L) (a : ℕ →₀ ℝ) :=
  a.sum fun n r => r * corr N L β x n

/-- The time-band estimate tested on finite cosine series. The small term
v is a uniform bound on the test close to frequency zero and the half-period. -/
def Bands (N : ℕ+) (β : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
    ∀ᶠ L in widths, ∀ (x : Square L) (a : ℕ →₀ ℝ) (u v : ℝ), 0 ≤ u → 0 ≤ v →
      (∀ θ, |wave a θ| ≤ u) →
      (∀ θ, Real.sin θ ^ 2 ≤ δ → |wave a θ| ≤ v) →
      |read N L β x a| ≤ C * (Real.exp (-c * radius x) * u + v)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
