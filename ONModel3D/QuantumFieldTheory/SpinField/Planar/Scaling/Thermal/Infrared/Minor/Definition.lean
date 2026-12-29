module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity.Lower

/-! Two columns on the original mesh suffice. The second may be the
outer dipole at twice its scale, or any bounded angle at the distant
wall. There is no truncated dipole column and no reflected Gram input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor

open Critical.Interaction Filter
open scoped Topology

open Mode (angle power entry radius signal)

def Test (R : Row) (G : ℝ → ℝ) (A : Dipole) (x : ℝ) (Y : Observable) : Prop :=
  Y = R.test G A (2*x) ∨ angle R x Y

def Small (R : Row) (G : ℝ → ℝ) (H A : Dipole) (r y z e : ℝ) (k : ℕ) (δ : ℝ) : Prop :=
  let x := 2^k*y
  ∀ Y : Observable, Test R G A x Y →
    |power e k * entry R G H y (R.test G A x) * (z * entry R G H r Y) -
      power e k * entry R G H y Y * (z * entry R G H r (R.test G A x))| ≤ δ

/-- The reference separation is fixed while taking the mesh and
physical limits. Only rows with the stated backward wall bounds enter. -/
def Resolution (L : ℕ → Row) (P : FieldLaw 2) (G : ℝ → ℝ)
    (H A : Dipole) (Q : FieldLaw 2) (e p : ℝ) : Prop :=
  ∀ r S z : ℕ → ℝ, Tendsto S atTop atTop → HasFieldLimit atTop (zoom P G ∘ S) Q →
    Shrinks (wallCost L G H) p r S z →
    ∀ j : ℕ, ∀ δ > (0:ℝ), ∀ᶠ k in atTop, ∀ᶠ i in atTop, ∀ᶠ n in atTop,
      Small (L n) G H A (r i) (radius (j+k) (S i)) (z i) e k δ

structure Bound (R : Row) (G : ℝ → ℝ) (H A : Dipole) (r x z e a N δ : ℝ) : Prop where
  step : |a * (signal R G H A r (2*x) z - (2:ℝ)^(-e) * signal R G H A r x z)| ≤
    δ * (1 + |signal R G H A r (2*x) z| + |signal R G H A r x z|)
  outer : a/2 * (z * fullPrediction R.β (R.radius (64*x)) (R.probe G H r)) ≤
    N * |signal R G H A r x z| + δ

/-- The angular constant may depend arbitrarily on the tolerance. -/
def Control (L : ℕ → Row) (G : ℝ → ℝ) (H A : Dipole) (r S z : ℕ → ℝ) (e a : ℝ) : Prop :=
  ∀ j : ℕ, ∀ δ > (0:ℝ), ∃ N : ℝ, ∀ᶠ i in atTop,
    Bound (L i) G H A (r i) (radius j (S i)) (z i) e a N δ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor
end
