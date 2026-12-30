module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab.Gram.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Record

/-! Obtain the reflected pairings of thermal magnetic words at arbitrary spatial displacements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab.Gram

section

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Stiffness.Markov (level lower upper reindex mirror mirror_apply)
open CenterPlane
open Recovery.Plane (face face_le)
open Reheat.Axis.Surface.Plane (Whole shift_preserves)

local notation "pastInfo" => observed 2 (lower 0 0)
local notation "nextInfo" => observed 2 (upper 0 0)
variable (β : Band)
local notation "μ" => ProbabilityMeasure.toMeasure (XY.freeState β)
local notation "E" => lpMeas ℂ ℂ face 2 μ
local notation "V" => lpMeas ℂ ℂ nextInfo 2 μ

open Recovery.Plane.Hole (Reading)
open Reheat.Axis.Surface.Lift (Cut Steps)
open Reheat.Axis.Surface.Plane (profile_ae profile_future record)

theorem profile_pair (t : ℕ → ℝ) (f : Cut → ℕ → Reading) (n : ℕ)
    (l m : Steps) {z : Site} (hz : z 0 = 0) :
    inner ℂ ((E).starProjection (Plane.profile t f n β l))
      (slide β z ((E).starProjection (Plane.profile t f n β m))) =
      ((∫ σ, record t f n l 0 (Recovery.Plane.Sample.turn σ) *
        record t f n m 0 (shift z σ) ∂μ : ℝ) : ℂ) := by
  rw [row_pair β hz (profile_future t f n β l) (profile_future t f n β m),
    L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  have hm := Stiffness.Markov.mirror_preserving (Plane.positive β) (Plane.phase β) 0 0
  filter_upwards [turn_ae β (Plane.profile t f n β l),
    hm.quasiMeasurePreserving.ae_eq_comp (profile_ae t f n β l),
    slide_ae β z (Plane.profile t f n β m),
    (shift_preserves β z).quasiMeasurePreserving.ae_eq_comp (profile_ae t f n β m)]
      with σ h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,RCLike.inner_apply]
  simp [Function.comp_apply,Recovery.Plane.Sample.turn,mul_comm]

end

section

open Critical Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Probe (measurable_value value_bound)
open Reheat.Axis.Surface.Plane
open Reheat.Axis.Surface.Lift (Steps Cut Positive)
open Recovery.Plane.Hole (Reading)
open Recovery.Strong
open Recovery (location)
open Selection.Letter.Packet.Field.Annulus (move measurable_move)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_apply)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {S : LatticeFamily} {b : ℕ → Band}
    {a z : ℕ → Spacing} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    (r : Surface.Realization ρ b Q π G (fun n => Mesh.field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (h : Reheat.Realization S b a z Q)

variable {M : MomentFamily 2} {hm : RepresentsMoments Q M} {t : ℕ → ℝ}
    (T : Probe.Traces hm) {f : Cut → ℕ → Reading}

open Scalar.Ambient.Carrier (mirror_preserving)

omit [IsProbabilityMeasure ρ] in
include r hS h in
theorem mirrored :
    Surface.Realization ρ b Q (fun n => Recovery.Plane.Sample.turn ∘ π n) (zeroMirror ∘ G)
      (fun n => Mesh.field S (fun _ => z n) (a n)) := by
  have hm (n : ℕ) : MeasurePreserving Recovery.Plane.Sample.turn
      (XY.freeState (b n)).toMeasure (XY.freeState (b n)).toMeasure :=
    Stiffness.Markov.mirror_preserving (Plane.positive (b n)) (Plane.phase (b n)) 0 0
  refine ⟨fun n => (hm n).comp (r.mesh n),
    (mirror_preserving hS ⟨b,a,z,h⟩).comp r.field,r.measurable,fun F => ?_⟩
  simp only [Function.comp_apply,Recovery.Plane.Sample.mirror hS,zeroMirror_apply]
  exact r.limit _

include r in
theorem rematch {π' : ℕ → Ξ → Config} {G' : Ξ → Field 2}
    (r' : Surface.Realization ρ b Q π' G' (fun n => Mesh.field S (fun _ => z n) (a n)))
    (hf : Matched ρ π G t T f) :
    Matched ρ π' G' t T f := by
  refine ⟨hf.fits,fun k => ?_⟩
  have hz (n) : MemLp (f k n).value 2 (XY.freeState (b n)).toMeasure :=
    MemLp.of_bound (measurable_value _).aestronglyMeasurable 1
      (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (value_bound _ σ))
  have hx : MemLp (normalized T k) 2 Q.toMeasure :=
    MemLp.of_bound (normalized_measurable T k).aestronglyMeasurable 1
      (.of_forall fun w => (Real.norm_eq_abs _).trans_le (normalized_bound T k w))

  exact (relocate_square r r' hz hx
    ⟨hx.comp_measurePreserving r.field,fun n => (hz n).comp_measurePreserving (r.mesh n),hf.limit k⟩).limit

end

section

open Critical Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Probe (measurable_value value_bound)
open Reheat.Axis.Surface.Plane
open Reheat.Axis.Surface.Lift (Steps Cut Positive)
open Recovery.Plane.Hole (Reading)
open Recovery.Strong
open Recovery (location)
open Selection.Letter.Packet.Field.Annulus (move measurable_move)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_apply)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {S : LatticeFamily} {b : ℕ → Band}
    {a z : ℕ → Spacing} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    (r : Surface.Realization ρ b Q π G (fun n => Mesh.field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (h : Reheat.Realization S b a z Q)

variable {M : MomentFamily 2} {hm : RepresentsMoments Q M} {t : ℕ → ℝ}
    (T : Probe.Traces hm) {f : Cut → ℕ → Reading}

open Scalar.Ambient.Carrier (mirror_preserving)

include r hS h

theorem record_pair (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (hf : Matched ρ π G t T f)
    {l m : Steps} (hl : Lift.Positive l) (hm : Lift.Positive m)
    {u : ℕ → Site} {v : Point 2} (hu : Tendsto (fun n => location (a n) (u n)) atTop (𝓝 v)) :
    Tendsto (fun n => ∫ σ, record t f n l 0 (Recovery.Plane.Sample.turn σ) *
      record t f n m 0 (shift (u n) σ) ∂(XY.freeState (b n)).toMeasure) atTop
      (𝓝 (∫ w, Lift.observe T l 0 (zeroMirror w) * Lift.observe T m 0 (move v w) ∂Q.toMeasure)) := by
  have h₁ := record_limit (mirrored r hS h) hS h ht he T
    (rematch r T (mirrored r hS h) hf) l hl
  have h₂ := record_limit (shifted r hS h hu) hS h ht he T
    (shifted_matches r hS h T hf hu) m hm
  have hlim := (h₁.mul h₂).integral
  let X (w : Field 2) := Lift.observe T l 0 (zeroMirror w) * Lift.observe T m 0 (move v w)
  have hX : Measurable X :=
    ((measurable_observe T l 0).comp (mirror_preserving hS (show Q ∈ family S from ⟨b,a,z,h⟩)).measurable).mul
      ((measurable_observe T m 0).comp (measurable_move _))
  have hmap : (∫ ξ, X (G ξ) ∂ρ) = ∫ w, X w ∂Q.toMeasure := by
    rw [← r.field.map_eq,integral_map r.field.measurable.aemeasurable hX.aestronglyMeasurable]
  rw [← hmap]
  refine hlim.congr fun n => ?_
  have hm : MeasurePreserving Recovery.Plane.Sample.turn
      (XY.freeState (b n)).toMeasure (XY.freeState (b n)).toMeasure :=
    Stiffness.Markov.mirror_preserving (Plane.positive (b n)) (Plane.phase (b n)) 0 0
  have hy := ((measurable_record t f n l 0).comp hm.measurable).mul
    ((measurable_record t f n m 0).comp (shift_preserves (b n) (u n)).measurable)
  rw [← (r.mesh n).map_eq]
  exact (integral_map (r.mesh n).measurable.aemeasurable hy.aestronglyMeasurable).symm

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab.Gram
end
