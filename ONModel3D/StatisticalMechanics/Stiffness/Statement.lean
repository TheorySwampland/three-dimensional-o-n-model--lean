module

public import ONModel3D.StatisticalMechanics.Stiffness.Definition

/-! Interfaces between the spectral regularity of a homogeneous phase, the
isotropic low-momentum limit of the twist and the amplitude of the spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open Filter MeasureTheory
open scoped InnerProductSpace Topology

variable {N : ℕ+}

/-- The symbol grows at most like the inverse `s`-th power of the squared
momentum, and its modulus of continuity is the same at every small scale. -/
structure IsScaleRegular (s : ℕ) (F : Momentum → ℂ) : Prop where
  bound : ∃ C : ℝ, ∀ k ∈ zone, k ≠ 0 → momentumSq k ^ s * ‖F k‖ ≤ C
  modulus : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ k l : Momentum, k ≠ 0 →
    (∀ i, |k i| ≤ 1) → (∀ i, |l i| ≤ 1) → momentumSq (l - k) ≤ δ * momentumSq k →
      momentumSq k ^ s * ‖F l - F k‖ ≤ ε

/-- A stationary Gibbs state whose mean has the maximal length. -/
structure IsPhase (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  stationary : IsTranslationInvariant ν
  gibbs : IsGibbsState β ν
  length : ‖magnetization ν‖ = spontaneousMagnetization N β

/-- The connected two-point kernel of two spin components. -/
def spinKernel (ν : ProbabilityMeasure (SpinConfiguration N)) (u v : SpinSpace N) (x : Site) : ℝ :=
  ∫ σ, ⟪u, (σ 0).val - magnetization ν⟫_ℝ * ⟪v, (σ x).val - magnetization ν⟫_ℝ ∂ν.toMeasure

/-- The displacement between the midpoints of two oriented bonds. -/
def midpoint (i j : Fin 3) : Momentum := (Pi.single j 1 - Pi.single i 1) / 2

/-- The rotation generator in two coordinate directions. -/
def basicRotation (p q : Fin N) : SpinSpace N →L[ℝ] SpinSpace N :=
  (innerSL ℝ (EuclideanSpace.single p (1:ℝ))).smulRight (EuclideanSpace.single q 1) -
    (innerSL ℝ (EuclideanSpace.single q (1:ℝ))).smulRight (EuclideanSpace.single p 1)

/-- Every spin component has a regular Newton-type symbol. -/
def HasSpinSymbols (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ u v : SpinSpace N, ∃ F, HasSymbol (spinKernel ν u v) 0 F ∧ IsScaleRegular 1 F

/-- Every pair of skew generators has a bounded regular twist symbol. -/
def HasTwistSymbols (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ T S : SpinSpace N →L[ℝ] SpinSpace N, T.adjoint = -T → S.adjoint = -S →
    ∀ i j : Fin 3, ∃ F, HasSymbol (twist β ν T S i j) (midpoint i j) F ∧ IsScaleRegular 0 F

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
