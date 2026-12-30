module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Total.Range
import Mathlib.Tactic.Linarith

/-! Time reflection on the plane record. The difference between a
record and its reflection still belongs to the completed future.
Its reflected square is nonnegative by the representation formula.
It is also the negative of its ordinary squared norm. -/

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

private theorem reverse_twice (x : Lp ℂ 2 Q.toMeasure) :
    Carrier.reverse hS hQ (Carrier.reverse hS hQ x) = x := by
  apply Lp.ext
  refine ((Carrier.reverse_ae hS hQ _).trans
    ((Carrier.mirror_preserving hS hQ).quasiMeasurePreserving.ae_eq_comp
      (Carrier.reverse_ae hS hQ x))).trans ?_
  exact .of_forall fun ω => congrArg x (zeroMirror_twice ω)

theorem plane_le (hS : IsRawField S) (hQ : Q ∈ Reheat.family S) (T : Probe.Traces hm) :
    planeSpace Q ≤ Carrier.future hS hQ T :=
  (support_future hS hQ).trans (Carrier.Total.contains_future hS hQ T)

private theorem reverse_plane (x : space Q) :
    Carrier.reverse hS hQ x.val ∈ Carrier.future hS hQ T := by
  refine Carrier.Total.contains_future hS hQ T ?_
  have hx := mem_lpMeas_iff_aestronglyMeasurable.mp (support_past hS hQ x.property)
  refine mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨hx.mk x.val ∘ zeroMirror, hx.stronglyMeasurable_mk.comp_measurable zeroMirror_lower, ?_⟩
  exact (Carrier.reverse_ae hS hQ x.val).trans
    ((Carrier.mirror_preserving hS hQ).quasiMeasurePreserving.ae_eq_comp hx.ae_eq_mk)

variable (r : Carrier.Represents hS hQ T C Ω B J)

include r in
theorem fixed_complex (x : space Q) : Carrier.reverse hS hQ x.val = x.val := by
  let y := Carrier.reverse hS hQ x.val - x.val
  have hy : y ∈ Carrier.future hS hQ T :=
    Submodule.sub_mem _ (reverse_plane x) (plane_le hS hQ T x.property)
  have hr : Carrier.reverse hS hQ y = -y := by
    dsimp only [y]
    rw [map_sub,reverse_twice,neg_sub]
  have he : ‖J y‖ ^ 2 = -‖y‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),r.gram hy hy,hr,inner_neg_left,
      map_neg,inner_self_eq_norm_sq]
  exact sub_eq_zero.mp (norm_eq_zero.mp (show ‖y‖ = 0 by
    nlinarith only [he,sq_nonneg ‖J y‖,sq_nonneg ‖y‖]))

/-- The restriction of the represented future to the plane is isometric. -/
def j (r : Carrier.Represents hS hQ T C Ω B J) : space Q →ₗᵢ[ℂ] H where
  toLinearMap := J.toLinearMap.comp (planeSpace Q).subtype
  norm_map' x := by
    change ‖J x.val‖ = ‖x.val‖
    have hx := plane_le hS hQ T x.property
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),r.gram hx hx,fixed_complex r x,inner_self_eq_norm_sq]

theorem j_apply (x : space Q) : j r x = J x.val := rfl

theorem j_vacuum : j r (Recovery.Plane.vacuum Q) = Ω := r.unit

theorem j_cut (k : Cut) (x : space Q) :
    j r (T.op k.letter k.pos x) = B k (j r x) := by
  rw [j_apply,Probe.Traces.op,Margin.Sequence.Reading.multiplier_val]
  exact r.cut_map k (plane_le hS hQ T x.property)

theorem j_range : Set.range (j r) ⊆ (Lift.cyclic C Ω B : Set H) := by
  rintro _ ⟨x,rfl⟩
  exact Carrier.Total.image r (support_future hS hQ x.property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm
end
