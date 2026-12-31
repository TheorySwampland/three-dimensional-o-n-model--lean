module

public import ONModel3D.StatisticalMechanics.Cylinder.Selected.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Cube
public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Wire

/-! Centered exponential moments on the periodic rectangular lattice.
The same bound covers every translated subfamily of the selected boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spread

open MeasureTheory PhaseDiagram
open High (Torus)
open Selected (Size)

def Bounds (N : ℕ+) (β : ℝ) (P : ℕ) (C : ℝ) : Prop :=
  ∀ {L a b d : ℕ+}, Size P L a b d → ∀ {r : ℕ} {U : Finset Site},
    U ⊆ box L.val → Set.InjOn (High.box a b d) (U : Set Site) →
    (∀ u ∈ U, (∑ v ∈ U, (1 + dist u v)⁻¹) ≤ Scalar.spreadEnergy * (r:ℝ)^2) →
    ∀ (x : Torus a b d) (h : ℝ) (c : Fin N) (t : ℝ),
    let S := U.image (Posterior.place x (High.box a b d))
    (∫ σ, Real.exp (t * ((∑ i ∈ S, (σ i).val c) - (S.card:ℝ) * torusMean σ c))
      ∂Ghost.law N β (High.box a b d) h) ≤ Real.exp (C * t^2 * (r:ℝ)^2 * S.card)

def Local (N : ℕ+) (β : ℝ) (P : ℕ) (C : ℝ) : Prop :=
  ∀ {L a b d : ℕ+}, Size P L a b d → ∀ {n : ℕ}, 1 ≤ n → n ≤ L.val →
    ∀ (h : ℝ) (c : Fin N) (t : ℝ),
    (∫ σ, Real.exp (t * ((∑ i ∈ (Typical.cube n).image (High.box a b d), (σ i).val c) -
        (n:ℝ)^3 * torusMean σ c)) ∂Ghost.law N β (High.box a b d) h) ≤
      Real.exp (C * t^2 * (n:ℝ)^5)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spread
end
