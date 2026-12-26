module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.High
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Posterior

/-! A variational form of the positive-part trace in anisotropy/spectral.md.
The rows can be an arbitrary orthonormal family, chosen after observing
the record. We also allow arbitrary contractions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral

open MeasureTheory LeeYang PhaseDiagram Moderate
open scoped Matrix

variable {I T : Type} [Fintype I] [Fintype T] {N : ℕ+} {a b : Fin N}

/-- The adjoint of the row operator has norm at most one. -/
def Contract (Q : I → T → ℝ) : Prop :=
  ∀ w : I → ℝ, ∑ x, (∑ i, w i * Q i x)^2 ≤ ∑ i, w i ^ 2

def test (K : Matrix T T ℝ) (Q : I → T → ℝ) : ℝ :=
  ∑ i, ∑ x, ∑ y, Q i x * Q i y * K x y

/-- The excess of the trace above the scalar level L is at most e. -/
def Bound (K : Matrix T T ℝ) (L e : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (Q : I → T → ℝ), Contract Q → test K Q ≤ L * Fintype.card I + e

def difference {k : ℕ} (R : ℕ) : Matrix (DyadicTorus k) (DyadicTorus k) ℝ :=
  Matrix.of (Record.defect R)

def high {k : ℕ} (R : ℕ) (K : Matrix (DyadicTorus k) (DyadicTorus k) ℝ) :=
  difference R * K * (difference R)ᵀ

def transverse [DecidableEq T] (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ)
    (S : Finset (Vertex T)) (σ : Vertex T → Spin N) : Matrix T T ℝ :=
  Matrix.of fun i j => look hab H (fun τ => (τ (.inr i)).val b * (τ (.inr j)).val b) S σ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
