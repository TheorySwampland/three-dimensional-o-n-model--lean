module

public import ONModel3D.Definition
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Spherical spins on a finite graph

The real interaction has a distinguished axis. Transverse bond operators may
depend on the edge. Each site may carry a transverse quadratic penalty.
See the finite-graph action in equation (1) of the linked Lee–Yang draft.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+}

/-- The space orthogonal to the distinguished unit spin direction. -/
abbrev transverse (e : Spin N) : Submodule ℝ (SpinSpace N) := (ℝ ∙ e.val)ᗮ

/-- Partition function with respect to independent uniform spins.
Each edge contributes once, with its endpoints in the given order.
The complex transverse source has real part `p` and imaginary part `q`.
Both pairings use the real inner product before extension to complex scalars. -/
def partitionFunction {V E : Type*} [Fintype V] [Fintype E]
    (u v : E → V) (e : Spin N) (J : E → ℝ)
    (L : E → transverse e →L[ℝ] transverse e)
    (A : V → transverse e →L[ℝ] transverse e)
    (h : V → ℂ) (p q : V → transverse e) : ℂ :=
  ∫ σ : V → Spin N,
    let x := fun i => ⟪e.val, (σ i).val⟫_ℝ
    let y := fun i => (transverse e).orthogonalProjectionOnto (σ i).val
    let bond : ℝ := ∑ b, (J b * x (u b) * x (v b) + ⟪y (u b), L b (y (v b))⟫_ℝ)
    let site : ℂ := ∑ i, (h i * x i + (⟪p i, y i⟫_ℝ : ℂ) +
      Complex.I * ⟪q i, y i⟫_ℝ - ⟪y i, A i (y i)⟫_ℝ)
    Complex.exp (bond + site)
  ∂(Measure.pi fun _ : V => sphereLaw N)

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
