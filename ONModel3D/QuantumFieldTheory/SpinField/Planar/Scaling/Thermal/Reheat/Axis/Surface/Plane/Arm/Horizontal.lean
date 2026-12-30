module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Exponent

/-! Along the initial plane, translating a completed magnetic record
preserves that record. Its physical image is therefore invariant under
the horizontal translation group. -/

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

open Divergence.Field (spatial)
open Selection.Letter.Packet.Field.Annulus (move)
open UniqueCFT.Geometry.Pulse (plane)
open UniqueCFT.Geometry.Wedge (Translation)

private theorem translated_mem (hS : IsRawField S) (hQ : Q ∈ Reheat.family S)
    (x : space Q) (y : Point 2) (hy : y 0 = 0) :
    Carrier.translate hS hQ y x.val ∈ planeSpace Q := by
  have hx := mem_lpMeas_iff_aestronglyMeasurable.mp x.property
  have h : @Measurable (Field 2) (Field 2) zeroRecord zeroRecord (move y) :=
    move_record (a := 0) (b := 0) (by rw [hy,sub_zero])
  refine mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨hx.mk x.val ∘ move y,hx.stronglyMeasurable_mk.comp_measurable h,?_⟩
  exact (Carrier.translate_ae hS hQ y x.val).trans
    ((stationary hS hQ y).quasiMeasurePreserving.ae_eq_comp hx.ae_eq_mk)

variable {V : Critical.Rotation.Plane → H →L[ℂ] H}
    (R : Carrier.Realizes hS hQ T C Ω B J V)

theorem j_space (y : Critical.Rotation.Plane) (x : space Q) :
    V y (j R.toRepresents x) ∈ Set.range (j R.toRepresents) := by
  have h := translated_mem hS hQ x (spatial y) rfl
  exact ⟨⟨_,h⟩,R.space y (plane_le hS hQ T x.property) (plane_le hS hQ T h)⟩

theorem horizontal {U : Translation H}
    (hv : ∀ y, V y = U.op (plane (Divergence.Slice.chart y)))
    (z : ℂ) (x : H) (hx : x ∈ Set.range (j R.toRepresents)) :
    U.op (plane z) x ∈ Set.range (j R.toRepresents) := by
  obtain ⟨v,rfl⟩ := hx
  let y : Critical.Rotation.Plane := WithLp.toLp 2 ![z.im,z.re]
  have he : Divergence.Slice.chart y = z := Complex.ext rfl rfl
  rw [← he,← hv]
  exact j_space R y v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm
end
