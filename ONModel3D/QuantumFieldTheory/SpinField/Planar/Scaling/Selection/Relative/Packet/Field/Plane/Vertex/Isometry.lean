module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Shared

/-! Read the Hilbert space as the unit-sphere magnetic record.
Projection leaves the radial readout of each interior test intact,
and the magnetic windows have dense radial span. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical MeasureTheory Filter Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config)
open Stress.Shear.Net.Window (Atom placed reflected radial)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

open Critical.Interaction (radius)
open NonGaussian (betaChi)
open Recovery.Separation.Boundary (Markov)
open Recovery.Strong.Magnetic (info)
variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

variable (h : Joint Q)

def onSphere : Radial.Ambient Q →L[ℝ] Shared Q :=
  condExpL2 ℝ ℝ h.le

theorem cross (x : Radial.interior Q 0 unit) (y : Radial.exterior s 0 unit) :
    ⟪(onSphere h x.val).val,y.val⟫ = ⟪x.val,y.val⟫ := by
  have he := Projection.factor h ((remote_mem s 0 unit y.val).mp y.property)
    ((chamber_mem s 0 unit x.val).mp x.property)
  rw [Projection.symmetric] at he
  exact (real_inner_comm ..).trans (he.trans (real_inner_comm ..))

theorem projection (x : Radial.interior Q 0 unit) :
    read s h (onSphere h x.val) = Radial.inward s 0 unit x := by
  apply ext s
  intro a
  rw [← read_outside s unit a]
  exact (Radial.pairing s 0 unit (interior s h (onSphere h x.val)) (outside s unit a)).symm.trans
    ((cross s h x (outside s unit a)).trans (Radial.pairing s 0 unit x (outside s unit a)))

theorem surjective : Function.Surjective (read s h) := by
  let U := LinearMap.range (read s h).toLinearMap
  have : Fact (sphere ≤ inferInstanceAs (MeasurableSpace (Field 2))) := ⟨h.le⟩
  have hc : IsClosed (U : Set (space Q Δ)) := (read s h).isometry.isClosedEmbedding.isClosed_range
  have hu : U = ⊤ := total s hc fun a =>
    ⟨onSphere h (inside s unit a).val,(projection s h _).trans (read_inside s unit a)⟩
  intro x
  change x ∈ U
  rw [hu]
  exact Submodule.mem_top

def identify : Shared Q ≃ₗᵢ[ℝ] space Q Δ :=
  LinearIsometryEquiv.ofSurjective (read s h) (surjective s h)

def realize : space Q Δ →ₗᵢ[ℝ] Radial.Ambient Q :=
  (Shared Q).subtypeₗᵢ.comp (identify s h).symm.toLinearIsometry

theorem realize_inner (z : space Q Δ) (x : Radial.interior Q 0 unit) :
    ⟪realize s h z,x.val⟫ = ⟪z,Radial.inward s 0 unit x⟫ := by
  let w := (identify s h).symm z
  have hw : Radial.outward s 0 unit (exterior s h w) = z :=
    (common s h w).1.symm.trans ((identify s h).apply_symm_apply z)
  exact (real_inner_comm ..).trans ((Radial.pairing s 0 unit x (exterior s h w)).trans
    (by rw [hw,real_inner_comm]))

theorem realize_outer (z : space Q Δ) (y : Radial.exterior s 0 unit) :
    ⟪realize s h z,y.val⟫ = ⟪z,Radial.outward s 0 unit y⟫ := by
  let w := (identify s h).symm z
  have hw : Radial.inward s 0 unit (interior s h w) = z :=
    (identify s h).apply_symm_apply z
  exact (Radial.pairing s 0 unit (interior s h w) y).trans (by rw [hw])

theorem realize_projection (x : Radial.interior Q 0 unit) :
    realize s h (Radial.inward s 0 unit x) = (onSphere h x.val).val := by
  rw [← projection s h x]
  exact congrArg Subtype.val ((identify s h).symm_apply_apply (onSphere h x.val))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
