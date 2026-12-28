module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Definition

/-! A rooted pair and triangle table tested by arbitrary scalar
coefficients. The same construction evaluates the strain, the quadratic
term and the residual term in the Ward expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology


abbrev Weight (I : Type) := ∀ n : ℕ, (Fin n → I) → (Fin n → Posterior.Axis) → ℝ

variable {I : Type}

def Bounded (T : Grid.Table I) (M L : ℝ) (w : Weight I) : Prop :=
  ∀ n ≤ 3, ∀ i, Grid.Included T M n i → ∀ b, |w n i b| ≤ L * M ^ 3

variable [Fintype I]

open scoped Classical in
def chain (ν : Grid.Law) (M : ℝ) (w : Weight I) (T : Grid.Table I)
    (y : I × Fin 2 → ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ)⁻¹ * ∑ i : Fin n → I,
    if Grid.Included T M n i then
      ∑ b : Fin n → Posterior.Axis, w n i b * Posterior.mixed ν T.signal T.velocity y n i b
    else 0

def strain (ν : Grid.Law) (M : ℝ) (w : Weight I) (T : Grid.Table I)
    (y : I × Fin 2 → ℝ) : ℝ :=
  chain ν M w T y 2 + chain ν M w T y 3

def root (ν : Grid.Law) (M : ℝ) (w : Weight I) (T : Grid.Table I) : Observable :=
  fun σ => ∫ ξ, strain ν M w T (Grid.report T σ ξ) ∂Grid.noise I

def raw (ν : Grid.Law) (ℓ M K : ℝ) {Ω : Type} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    (D : Ω → Grid.Table I) (w : Ω → Weight I) : Observable :=
  fun σ => K * ℓ⁻¹ ^ 3 * ∫ ω, Grid.centered ν (root ν M (w ω) (D ω)) σ ∂μ.toMeasure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
