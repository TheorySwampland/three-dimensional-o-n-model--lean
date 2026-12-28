module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Exterior

/-!
# Square-integrable functions seen outside a ball

Magnetic products supported away from a closed ball span a closed space.
Inversion in its sphere maps this space contractively to the radial
Hilbert space. A function inside the ball and one outside are paired by
their two radial images.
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

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}


/-- The closed span of magnetic products strictly outside a ball. -/
@[expose] def outerSpace (hm : HasProducts μ) (Δ : ℝ) (x : Point 2) (r : Spacing) :
    Submodule ℝ (Space μ) :=
  (Submodule.span ℝ (Set.range (reflected hm Δ x r))).topologicalClosure

/-- The radial vector of a function outside the ball. -/
@[expose] def image (K : Kernel 2) (hm : HasProducts μ) (Δ : ℝ) (x : Point 2) (r : Spacing) :
    outerSpace hm Δ x r →L[ℝ] Magnetic K Δ :=
  Packet.linear rfl (fun a : Atom => radial K Δ a.val)

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hm : HasProducts μ)
    (x : Point 2) (r : Spacing)

include hν hS h

theorem outer_cross (a b : Atom) :
    ⟪radial K Δ a.val,radial K Δ b.val⟫ = ⟪reflected hm Δ x r a,placed hm Δ x r b⟫ := by
  rw [real_inner_comm, real_inner_comm (placed hm Δ x r b)]
  exact Window.cross hm h.moments h.covariance (magneticExtension_conformal hν hS h) x r b a

theorem image_norm (F : outerSpace hm Δ x r) : ‖image K hm Δ x r F‖ ≤ ‖F‖ :=
  Packet.linear_norm (V := fun a : Atom => radial K Δ a.val) rfl
    (fun a b => (Window.reflected_isometry hm h.covariance x r a b).symm)
    (outer_cross hν hS h hm x r) F

theorem image_single (F : outerSpace hm Δ x r) (a : Atom)
    (hF : (F : Space μ) = reflected hm Δ x r a) : image K hm Δ x r F = radial K Δ a.val :=
  Packet.single (V := fun a : Atom => radial K Δ a.val) rfl
    (fun a b => (Window.reflected_isometry hm h.covariance x r a b).symm)
    (outer_cross hν hS h hm x r) F a hF

/-- The ordinary pairing across the sphere is the radial pairing. -/
theorem inner_image (P : localSpace μ x r.val) (F : outerSpace hm Δ x r) :
    ⟪(P : Space μ),(F : Space μ)⟫ =
      ⟪contraction hν hS h hm x r P,image K hm Δ x r F⟫ := by
  rw [real_inner_comm, real_inner_comm (image K hm Δ x r F)]
  refine Packet.test (V := fun a : Atom => radial K Δ a.val) rfl
    (fun a b => (Window.reflected_isometry hm h.covariance x r a b).symm)
    (outer_cross hν hS h hm x r) F fun a => ?_
  rw [real_inner_comm, real_inner_comm (contraction hν hS h hm x r P)]
  exact Window.contraction_inner hν hS h hm x r P a.property

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
