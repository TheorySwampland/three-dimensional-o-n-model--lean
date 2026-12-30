module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Word

/-! Realize every bounded magnetic reading by a local operator on
the physical vacuum sector. Only the discrete row projections enter
the ordered expectations. The continuum limit is taken on a common
coupling after all the spacings in a given word have been fixed. -/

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

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Index) ≤ mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    (T : Probe.Traces hm) {f : Cut → ℕ → Reading}

local notation "htU" => ht.mono_left hu

include r hS h ht he

theorem record_integral (hf : Matched ρ π G t T f) (l : Steps) (hl : ∀ z ∈ l, 0 < z.1) :
    Tendsto (fun n => ∫ σ, record t f n l 0 σ ∂(XY.freeState (b n)).toMeasure)
      atTop (𝓝 (∫ w, Lift.observe T l 0 w ∂Q.toMeasure)) := by
  have hc := (record_limit r hS h ht he T hf l hl).integral
  rw [← r.field.map_eq,integral_map r.field.measurable.aemeasurable
    (measurable_observe T l 0).aestronglyMeasurable]
  refine hc.congr fun n => ?_
  rw [← (r.mesh n).map_eq,integral_map (r.mesh n).measurable.aemeasurable
    (measurable_record t f n l 0).aestronglyMeasurable]
  rfl

theorem signal_wick (hf : Matched ρ π G t T f) :
    Lift.Wick T (time b hv htU) (origin b hv htU) (signal b hv htU f) := by
  refine ⟨probe_clock b hv htU,signal_self b hv htU f,signal_norm b hv htU hf.fits,?_⟩
  intro l hl
  rw [← (realize b hv htU).inner_map_map,realize_origin,
    realize_chain b hv htU hf.fits l hl,← embed_vacuum b hv,LinearIsometry.inner_map_map]
  refine tendsto_nhds_unique (inner_vector U (vacuum b) (chain b t f l)) ?_
  refine ((Complex.continuous_ofReal.tendsto _).comp
    ((record_integral r hS h ht he T hf l hl).mono_left hu)).congr fun n => ?_
  exact (chain_inner b t f l n).symm

theorem wick (hfit : Available ρ π G t T) :
    ∃ B, Lift.Wick T (time b hv htU) (origin b hv htU) B ∧
      ∀ k : Cut, B k ∈ localNet b hv htU (rectangle k.d k.e) := by
  obtain ⟨f,hf⟩ := choose_readings T hfit
  exact ⟨signal b hv htU f,signal_wick r hS h hu hv ht he T hf,
    signal_local b hv htU hf.fits⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
