module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Fixed

/-! Identification of the magnetic sector before constructing
separating frames. The Markov factorization identifies the reflected
form on the future with orthogonal projection on the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm

open Critical Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane
open Recovery.Strong.Magnetic (info info_le info_mono)
open Recovery.Plane (future past recordSpace planeSpace halfSpace futureSpace)
open scoped Topology ComplexInnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2}

open Equator.Rigid.Special.Axis
open Recovery.Plane (space)
open Scalar.Ambient
open Surface.Lift (Cut)
variable {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ℂ → H →L[ℂ] H} {B : Cut → H →L[ℂ] H} {Ω : H}
    {hS : IsRawField S} {hQ : Q ∈ Reheat.family S} {T : Probe.Traces hm}
    {J : Lp ℂ 2 Q.toMeasure →L[ℂ] H}

open scoped InnerProductSpace
open UniqueCFT.Entropy.Kosaki
open Recovery.Separation.Boundary (Markov)

variable (r : Carrier.Represents hS hQ T C Ω B J)
    (h : Markov Q.toMeasure (info future) (info past) zeroRecord)

include h in
private theorem separation : GermSeparation (recordSpace Q) (halfSpace Q future) (halfSpace Q past) := by
  intro x hx y hy
  have hp := Projection.factor (x := x) (y := y) h (mem_lpMeas_iff_aestronglyMeasurable.mp hx)
    (mem_lpMeas_iff_aestronglyMeasurable.mp hy)
  change ⟪x,y⟫_ℝ = ⟪Projection.operator Q.toMeasure h.le x,Projection.operator Q.toMeasure h.le y⟫_ℝ
  rw [← hp,real_inner_comm (Projection.operator Q.toMeasure h.le y) (Projection.operator Q.toMeasure h.le x),
    Projection.inner h.le y (Projection.range h.le x),real_inner_comm (Projection.operator Q.toMeasure h.le x) y]

include r in
private theorem fixed_real (x : Lp ℝ 2 Q.toMeasure) (hx : x ∈ recordSpace Q) :
    Lp.compMeasurePreservingₗᵢ ℝ zeroMirror (Carrier.mirror_preserving hS hQ) x = x := by
  have he : Lp.compMeasurePreservingₗᵢ ℂ zeroMirror (Carrier.mirror_preserving hS hQ)
      (complexVector x) = complexVector x := fixed_complex r ⟨_,complexVector_mem hx⟩
  rw [complexVector_comp] at he
  apply ext_inner_left ℝ
  intro y
  apply Complex.ofReal_injective
  rw [← complexVector_inner,← complexVector_inner,he]

include r h

theorem reflected {x y : Lp ℂ 2 Q.toMeasure}
    (hx : x ∈ futureSpace Q) (hy : y ∈ futureSpace Q) :
    ⟪J x,J y⟫_ℂ = ⟪Recovery.Plane.project Q x, Recovery.Plane.project Q y⟫_ℂ := by
  rw [r.gram (Carrier.Total.contains_future hS hQ T hx)
    (Carrier.Total.contains_future hS hQ T hy)]
  exact (separation h).reflected_complex (Carrier.mirror_preserving hS hQ) (fixed_real r)
    (fun _ hu => mem_lpMeas_iff_aestronglyMeasurable.mpr
      (Projection.pull_read _ zeroMirror_upper (mem_lpMeas_iff_aestronglyMeasurable.mp hu))) hx hy

theorem on_future {x : Lp ℂ 2 Q.toMeasure} (hx : x ∈ futureSpace Q) :
    J x = j r (Recovery.Plane.project Q x) := by
  let y := Recovery.Plane.project Q x
  have hy := support_future hS hQ y.property
  have hp : Recovery.Plane.project Q y.val = y :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y
  change J x = J y.val
  rw [← sub_eq_zero,← map_sub,← inner_self_eq_zero (𝕜 := ℂ),
    reflected r h (Submodule.sub_mem _ hx hy) (Submodule.sub_mem _ hx hy),
    map_sub,hp]
  change ⟪y-y,y-y⟫_ℂ = 0
  rw [sub_self,inner_zero_left]

theorem range_eq : Set.range (j r) = (Lift.cyclic C Ω B : Set H) := by
  refine Set.Subset.antisymm (j_range r) ?_
  rw [← Carrier.Total.range_eq r]
  refine closure_minimal ?_ (j r).isometry.isClosedEmbedding.isClosed_range
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,(on_future r h hx).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm
end
