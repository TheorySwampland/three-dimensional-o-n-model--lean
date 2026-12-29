module

public import ONModel3D.Definition
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.Fintype.Pi

/-! # Finite angular transfer kernel -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Kernel

open scoped BigOperators InnerProductSpace

/-- The weight of one bond at inverse temperature `β`. -/
def bond (β : ℝ) (s t : Spin 2) : ℝ :=
  Real.exp (β * ⟪s.val, t.val⟫_ℝ)

variable {σ B : Type*} [Fintype B]

/-- The bonds between successive layers. -/
def vertical (β : ℝ) (S : σ → Spin 2) : Matrix (B → σ) (B → σ) ℝ :=
  fun x y => ∏ i, bond β (S (x i)) (S (y i))

/-- Half of the within-layer interaction, split between the two transfer
steps adjacent to the layer. -/
def half (β : ℝ) (S : σ → Spin 2) (a b : B → B) (x : B → σ) : ℝ :=
  ∏ i, bond (β / 2) (S (x i)) (S (x (a i))) * bond (β / 2) (S (x i)) (S (x (b i)))

variable [Fintype σ]

/-- The transfer matrix for the uniform law on the finite configurations. -/
def transfer (β : ℝ) (S : σ → Spin 2) (a b : B → B) : Matrix (B → σ) (B → σ) ℝ := by
  classical
  exact fun x y => (Fintype.card (B → σ) : ℝ)⁻¹ * (half β S a b x * vertical β S x y * half β S a b y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Kernel
end
