module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! A sampled kernel along a vanishing mesh and the Gaussian readings
that identify its off-diagonal values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat

open Critical Critical.Interaction Collision Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

abbrev Shape := Point 2 → Point 2 → ℝ

def Sampled (ν : State) (z : UnitFn) (a : ℕ → Spacing) (K : Shape) : Prop :=
  ∀ x y : Point 2, x ≠ y →
    Tendsto (fun j => grid ν z (a j) x y) atTop (𝓝 (K x y))

def Radial (K : Shape) : Prop :=
  ∃ k : ℝ → ℝ, ContinuousOn k (Set.Ioi 0) ∧
    ∀ x y : Point 2, x ≠ y → K x y = k (radius (x - y))

def Represents (μ : FieldLaw 2) (K : Shape) : Prop :=
  ∀ f g : RealTest, let F := fun u : Point 2 × Point 2 => K u.1 u.2 * f u.1 * g u.2
                   Integrable F ∧ pair μ f g = ∫ u, F u

def weight (r : ℝ) (x : Point 2) : ℝ :=
  Real.exp (-(r ^ 2 * radius x ^ 2) / 4)

def Reads (p : RealTest) (Δ : ℝ) (μ : FieldLaw 2) : Prop :=
  ∀ r : Spacing, pair μ (Collision.Radial.density r p) (Collision.Radial.density r p) =
    2 * r.val ^ (2 * Δ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat
end
