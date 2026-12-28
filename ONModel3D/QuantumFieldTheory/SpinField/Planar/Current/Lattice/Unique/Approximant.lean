module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Left

/-!
# A symmetric approximation on sparse cubes

An exponential of the field on the right side is replaced by a function of
sparse cubes around the reflection plane. The replacement is even under the
reflection. The difference is almost orthogonal to every function left of
the width 4t and away from the cubes.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom Interior raw placed reflected radial contraction total)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology RealInnerProductSpace
open Critical.Interaction (Reconstructs)

variable {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {m : ℕ} {c : Fin m → Point 2} {r t N : ℝ} {e : Equiv.Perm (Fin m)} {F G : Space μ}


/-- The neighborhoods of the cubes which carry the approximation. -/
@[expose] def blocks (r : ℝ) (c : Fin m → Point 2) : Set (Point 2) := ⋃ i, {y | ‖y - c i‖ < 4 * r}

/-- The region where the approximation is tested. -/
@[expose] def beyond (r t : ℝ) (c : Fin m → Point 2) : Set (Point 2) :=
  {y | y 0 < 4 * t ∧ ∀ i, 4 * r < ‖y - c i‖}

/-- The function G of sparse symmetric cubes replaces F at width t. -/
structure Approximant (hm : Scaling.FirstZero.RegularLaw μ) (hw : Reconstructs μ M W) (F : Space μ)
    (t N r : ℝ) (c : Fin m → Point 2) (e : Equiv.Perm (Fin m)) (G : Space μ) : Prop where
  arranged : Arranged r t c
  thin : 5 * r ≤ t
  symmetric : ∀ i, c (e i) = flip 0 (c i)
  size : t ≤ N * r * (1 + |Real.log t|)
  carried : G ∈ regionSpace hm.products (blocks r c)
  even : mirrorSpace hm hw 0 G = G
  norm : ‖G‖ ≤ N
  near : ∀ Z ∈ regionSpace hm.products (beyond r t c), |⟪Z,F - G⟫| ≤ N * √t * (1 + ‖Z‖)

theorem blocks_open (r : ℝ) (c : Fin m → Point 2) : IsOpen (blocks r c) :=
  isOpen_iUnion fun _ => isOpen_lt (continuous_id.sub continuous_const).norm continuous_const

/-- The cubes stay inside the layer. -/
theorem blocks_layer (hc : Arranged r t c) {y : Point 2} (hy : y ∈ blocks r c) : |y 0| < t - r := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
  have hi' : ‖y - c i‖ < 4 * r := hi
  have h₁ := norm_le_pi_norm (y - c i) 0
  rw [Pi.sub_apply, Real.norm_eq_abs] at h₁
  have h₂ := abs_sub_abs_le_abs_sub (y 0) (c i 0)
  linarith only [h₁, h₂, hi', hc.layer i]

/-- The left side beyond the layer belongs to the region of the test. -/
theorem left_beyond (ht : 0 < t) (hc : Arranged r t c) {y : Point 2} (hy : y 0 < -t) : y ∈ beyond r t c := by
  refine ⟨?_, fun i => ?_⟩
  · linarith only [hy, ht]
  · have h₁ := norm_le_pi_norm (y - c i) 0
    rw [Pi.sub_apply, Real.norm_eq_abs] at h₁
    have h₂ := abs_le.mp h₁
    have h₃ := abs_le.mp (le_of_eq (rfl : |c i 0| = |c i 0|))
    linarith only [hy, h₂.1, h₃.1, hc.layer i, hc.positive]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
