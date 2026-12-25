module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Measure

/-! Reflection positive lattice kernels and their homogeneous limits in
summable/laplacian.md. Cubic symmetry leaves one coordinate mirror and one
face diagonal mirror. The margin of a lattice kernel is the least distance of
the sources from the mirror, it is one after the insertion of the Laplacian. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory QFTInfra.Foundation

/-- A cubic kernel, reflection positive for sources at distance at least `m`
from a coordinate or a face diagonal mirror. -/
structure Reflective (m : ℕ) (K : Site → ℝ) : Prop where
  flip : ∀ (i : Fin 3) x, K (Function.update x i (-x i)) = K x
  perm : ∀ (e : Equiv.Perm (Fin 3)) x, K (x ∘ e) = K x
  axis : ∀ (I : Type) [Fintype I] (x : I → Site) (c : I → ℝ) (n : ℕ), (∀ s, (m:ℤ) ≤ x s 0) →
    0 ≤ ∑ s, ∑ t, c s * c t *
      K ![x s 0 + x t 0 + n, x s 1 - x t 1, x s 2 - x t 2]
  diagonal : ∀ (I : Type) [Fintype I] (x : I → Site) (c : I → ℝ) (n : ℕ),
    (∀ s, (m:ℤ) ≤ x s 0 + x s 1) →
    0 ≤ ∑ s, ∑ t, c s * c t *
      K ![x s 0 + x t 1 + n, x s 1 + x t 0 + n, x s 2 - x t 2]

/-- A continuous cubic kernel of degree `-5` away from the origin, reflection
positive for points off the mirrors. -/
structure Homogeneous (B : Point 2 → ℝ) : Prop where
  continuous : ContinuousOn B {0}ᶜ
  scale : ∀ a : ℝ, 0 < a → ∀ x, x ≠ 0 → B (a • x) = B x / a^5
  flip : ∀ (i : Fin 3) x, B (Function.update x i (-x i)) = B x
  perm : ∀ (e : Equiv.Perm (Fin 3)) x, B (x ∘ e) = B x
  axis : ∀ (I : Type) [Fintype I] (x : I → Point 2) (c : I → ℝ), (∀ s, 0 < x s 0) →
    0 ≤ ∑ s, ∑ t, c s * c t * B ![x s 0 + x t 0, x s 1 - x t 1, x s 2 - x t 2]
  diagonal : ∀ (I : Type) [Fintype I] (x : I → Point 2) (c : I → ℝ),
    (∀ s, 0 < x s 0 + x s 1) →
    0 ≤ ∑ s, ∑ t, c s * c t * B ![x s 0 + x t 1, x s 1 + x t 0, x s 2 - x t 2]

/-- Rotation in the plane of the first two coordinates leaves only the angular
frequencies zero and four. -/
def Modes (B : Point 2 → ℝ) : Prop :=
  ∀ r z : ℝ, 0 < r → ∃ a b : ℝ, ∀ θ : ℝ,
    B ![r * Real.cos θ, r * Real.sin θ, z] = a + b * Real.cos (4*θ)

/-- The spherical mean of a homogeneous kernel is bounded below by its axial value. -/
def Rigid : Prop :=
  ∀ B : Point 2 → ℝ, Homogeneous B → ∀ φ : ℝ → ℝ, Continuous φ → (∀ s, 0 ≤ φ s) →
    ∀ a b : ℝ, 0 < a → (∀ s, φ s ≠ 0 → a ≤ s ∧ s ≤ b) →
    8/225 * B ![1,0,0] * ∫ x : Point 2, φ (∑ i, x i^2) / Real.sqrt (∑ i, x i^2)^5 ≤
      ∫ x : Point 2, B x * φ (∑ i, x i^2)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
