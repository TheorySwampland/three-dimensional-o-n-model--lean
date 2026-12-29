module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Cell.Geometry

/-! A report in the annulus and a reading in the exterior meet at
the unit sphere. The radial flow accounts for their scale separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Filter
open scoped Topology InnerProductSpace

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Stress (ConformalLaw magneticExtension)
open Stress.Shear
open Stress.Shear.Net (localSpace)
open Stress.Shear.Net.Window (Atom Interior placed reflected radial)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Positive (Magnetic)
open Stress.Insertion.Radial (BoundedOrbit flow)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Planar.Recovery.Layer.Match.Sphere renaming Row → Reading
open Uniqueness.Rank.Radial.Wall (RealizesRow)

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {X Y : Reading}

open Planar.Recovery.Layer.Match.Sphere.Row (pair pair_symm pair_move pair_invert invert_invert
  shrink_invert shrink_shrink shrink_unit pair_self)
open Planar.Recovery.Layer.Match.Sphere (rev)
open Stress.Multiple.Expansion.Window (width)
open Stress.Insertion.Radial (flow_symm)

theorem Cell.apply_bound {D : Set (Point 2)} (X : Cell D) (ω : Field 2) :
    |X.row.apply ω| ≤ 1 := X.bound _

theorem Cell.shrink_bound {D : Set (Point 2)} (X : Cell D) (Δ : ℝ) (r : Spacing)
    (ω : Field 2) : |(X.row.shrink Δ r).apply ω| ≤ 1 := X.bound _

theorem Cell.invert_bound {D : Set (Point 2)} (X : Cell D) (Δ : ℝ) (ω : Field 2) :
    |(X.row.invert Δ).apply ω| ≤ 1 := X.bound _

namespace Chart

variable (h : Chart μ K Δ)

def outer (X : Cell outside) : Magnetic K Δ :=
  h.project (X.inverted Δ) (square_of_bound μ (X.invert_bound Δ))

def middle (A : Cell annulus) : Magnetic K Δ :=
  h.project (A.shrunk Δ) (square_of_bound μ (A.shrink_bound Δ small))

theorem outer_norm (X : Cell outside) : ‖h.outer X‖ ≤ 1 :=
  h.norm_project _ _ (X.invert_bound Δ)

theorem middle_norm (A : Cell annulus) : ‖h.middle A‖ ≤ 1 :=
  h.norm_project _ _ (A.shrink_bound Δ small)

theorem project_eq {hx : X.inside} {hs : X.square μ} {hy : Y.inside} {ht : Y.square μ}
    (he : X = Y) : h.project hx hs = h.project hy ht := by
  subst Y
  rfl

theorem rev_upper {s : Spacing} (hs : s.val ≤ 1) : 1 ≤ (rev s).val :=
  (one_le_inv₀ s.property).mpr hs

/-- Inverting an enlarged exterior observation shrinks its radial vector. -/
theorem expand (X : Cell outside) (s : Spacing) (hs : s.val ≤ 1) :
    h.outer (X.expand Δ (rev s) (rev_upper hs)) =
      flow (magneticExtension K) Δ s.val (h.outer X) := by
  have hw : rev (rev s) = s := Subtype.ext (inv_inv s.val)
  have he : ((X.expand Δ (rev s) (rev_upper hs)).row.invert Δ) =
      (X.row.invert Δ).shrink Δ s := by
    rw [Cell.expand_row,shrink_invert X.good,hw]
  unfold outer
  rw [← h.project_flow _ _ hs]
  exact h.project_eq he

theorem bridge (A : Cell annulus) (X : Cell outside) (s : Spacing) (hs : s.val ≤ 1) :
    Planar.Recovery.Layer.Match.Sphere.Row.pair μ (A.row.shrink Δ (width s small)) X.row =
      ⟪h.middle A,flow (magneticExtension K) Δ s.val (h.outer X)⟫_ℝ := by
  rw [← flow_symm h.conformal h.bounded ⟨s.property,hs⟩]
  unfold middle outer
  rw [← h.project_flow _ _ hs,h.project_pair,invert_invert X.good,shrink_shrink]

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
