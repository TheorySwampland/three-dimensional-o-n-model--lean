module

public import UniqueCFT.Entropy.Kosaki.TrialLimit

/-! A one-sided comparison for positive-distance pairs. The uniform
hypothesis concerns the probability of a binary test under the two
states. The upper comparison only quantifies over bounded tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Filter Matrix MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Kosaki UniqueCFT.Entropy.Mutual
open scoped Matrix.Norms.L2Operator MatrixOrder Topology Kronecker

def Soft {ι : Type*} [Fintype ι] (ρ σ : Matrix ι ι ℝ) (C p : ℝ) : Prop :=
  ∀ u : ℝ, 1 ≤ u → ∀ P : Matrix ι ι ℝ, Pᵀ = P → P * P = P →
    (ρ * P).trace ≤ Real.exp u * (σ * P).trace + C/u^p

variable {ι : Type*} {I J : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]

def Test (l : Filter ι) (ρ : ∀ i, Matrix (I i × J i) (I i × J i) ℝ)
    (G : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ K : ℝ, 0 < K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in l, ∀ X : Matrix (I i × J i) (I i × J i) ℝ,
      ‖X‖ ≤ K → objective (ρ i) (product (ρ i)) t X ≤ G t + ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
