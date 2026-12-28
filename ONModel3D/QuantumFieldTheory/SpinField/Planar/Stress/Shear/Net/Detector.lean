module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Probe

/-! A continuous two-window detector. All assumptions are on the
ordinary magnetic probability space. Only the support radii follow
the mesh, and the sum of the costs is bounded uniformly in the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

open Scaling.Collision

variable {μ : FieldLaw 2}

/-- Three fixed pairwise separated compact regions for the local
observable and the two magnetic windows. -/
structure Support where
  region : Set (Point 2)
  left : Set (Point 2)
  right : Set (Point 2)
  compact : IsCompact region
  compact_left : IsCompact left
  compact_right : IsCompact right
  apart_left : Disjoint region left
  apart_right : Disjoint region right
  apart : Disjoint left right

/-- Finite sums of local readings tested against a common pair of
magnetic windows. Neither the number of terms nor the inverse of the
smallest radius has to be uniformly bounded. -/
structure Detector (hm : HasProducts μ) (D : ℝ) extends Support where
  f : ℝ → RealTest
  g : ℝ → RealTest
  active : ℝ → Finset ℕ
  r : ℝ → ℕ → ℝ
  P : ℝ → ℕ → Fin 3 → Point 2 → Space μ
  cost : ℝ → ℕ → ℝ
  C : ℝ
  positive : 0 < C
  windows : ∀ᶠ h in 𝓝[>] (0:ℝ),
    tsupport ⇑(f h) ⊆ left ∧ tsupport ⇑(g h) ⊆ right ∧
      (∫ x, |f h x|) ≤ C ∧ (∫ x, |g h x|) ≤ C
  small : ∀ δ : ℝ, 0 < δ → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ j ∈ active h, r h j ∈ Set.Ioo 0 δ
  total : ∀ᶠ h in 𝓝[>] (0:ℝ), (∑ j ∈ active h, cost h j) ≤ C
  local_reading : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ j ∈ active h, ∀ k : Fin 3, ∀ x ∈ region,
    P h j k x ∈ localSpace μ x (r h j) ∧
    Symmetry hm x (f h) (g h) k (P h j k x) ∧
    (r h j) ^ (3 - k.val) * ‖P h j k x‖ ≤ cost h j
  response : Tendsto (fun h => ∫ x in region, ∑ j ∈ active h, ∑ k,
    ⟪P h j k x,probe hm (f h) (g h) 0⟫) (𝓝[>] (0:ℝ)) (𝓝 D)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net
end
