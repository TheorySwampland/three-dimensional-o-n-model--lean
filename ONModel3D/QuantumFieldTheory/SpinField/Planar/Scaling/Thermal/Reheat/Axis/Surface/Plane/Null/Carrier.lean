module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Null.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Wick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab.Gram.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Spatial
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Shift

/-! Represent magnetic positive-time words and arbitrary planar displacements in the thermal Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Critical QFTInfra.Foundation
open Recovery.Separation.Transfer (Square)
open Selection.Letter.Packet.Field.Annulus (move)

open Selection.Letter.Packet.Field.Plane (zeroRecord_le)
open Recovery.Plane.Hole (Reading)
open Recovery.Strong
open Recovery (location)
open Equator.Rigid.Special.Axis
open Probe (Fits box box_bound box_continuous measurable_value value_bound)
open Light.Plane (rectangle)
open Lift (Steps Cut)

open Ultra

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {S : LatticeFamily} {b : ℕ → Band}
    {a z : ℕ → Spacing} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    (r : Surface.Realization ρ b Q π G (fun n => Mesh.field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (h : Reheat.Realization S b a z Q)

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hu : (U : Filter ℕ) ≤ atTop) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    (T : Probe.Traces hm) {f : Cut → ℕ → Reading}
open Equator.Plane (place)
open Equator.Plane.Bridge (place_zero)
open Equator.Rigid.Special.Axis.MagneticNet (offset_limit)
open Equator.Rigid.Special.Axis.Divergence
open Equator.Rigid.Special.Axis.Divergence.Field (spatial)
open Light.Plane (nested_le)
open Recovery.Plane.Cone.Position (offset)
open Cone.Position (ride ride_apply displacement motion_vector)
open Cone.Physical (embed_shift)
open Scalar.Ambient.Carrier (Realizes Represents realizes)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Selection.Letter.Packet.Field.Annulus (move)
open scoped InnerProductSpace

local notation "htU" => ht.mono_left hu
local notation "hv" => nested_le U hW
local notation "τ" => time b hv htU
local notation "Ω" => origin b hv htU
local notation "B" => signal b hv htU f
local notation "V" => Null.plane b hW htU

omit [IsProbabilityMeasure ρ] in
private theorem whole (hf : Matched ρ π G t T f) {l : Steps} (hl : Lift.Positive l) :
    toWhole b hW htU (Lift.act τ B l Ω) = vector U (chain b t f l) := by
  apply (embed b hv).injective
  rw [embed_toWhole,realize_chain b hv htU hf.fits l hl]

include r hS h he

theorem physical_pair (hf : Matched ρ π G t T f) (y : Critical.Rotation.Plane) {l m : Steps}
    (hl : Lift.Positive l) (hm : Lift.Positive m) :
    ⟪Lift.act τ B l Ω,V y (Lift.act τ B m Ω)⟫_ℂ =
      ∫ w, ((Lift.observe T l 0 (zeroMirror w) *
        Lift.observe T m 0 (move (spatial y) w) : ℝ) : ℂ) ∂Q.toMeasure := by
  rw [← (toWhole b hW htU).inner_map_map,Null.plane,embed_shift,
    whole hu hW ht T hf hl,whole hu hW ht T hf hm,Cone.Position.displacement,Cone.Position.motion_vector,
    integral_complex_ofReal]
  have hlm := Slab.Gram.record_pair r hS h T ht he hf hl hm (offset_limit ht he (Slice.chart y))
  refine tendsto_nhds_unique (inner_vector U (chain b t f l)
    (Cone.Position.ride b (offset t (Slice.chart y)) (chain b t f m))) ?_
  refine ((Complex.continuous_ofReal.tendsto _).comp (hlm.mono_left hu)).congr fun n => ?_
  rw [Cone.Position.ride_apply,chain_apply,chain_apply]
  exact (Slab.Gram.profile_pair (b n) t f n l m (place_zero (offset t (Slice.chart y) n))).symm

theorem represents_all (hf : Matched ρ π G t T f) (hQ : Q ∈ Reheat.family S) :
    ∃ J : Lp ℂ 2 Q.toMeasure →L[ℂ] Hilbert b hv htU, Realizes hS hQ T τ Ω B J V := by
  have hw := signal_wick r hS h hu hv ht he T hf
  obtain ⟨J,hJ⟩ := Scalar.Ambient.Carrier.represents hS hQ hw
  exact ⟨J,realizes hJ (Null.shifts b hW htU) (physical_pair r hS h hu hW ht he T hf)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
