module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Beam.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Observed.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Path.Conjugate

/-! A pair of shifted phases gives a real magnetic plane vector.
Dilation moves both slots with their prescribed time displacements,
and the real conditional expectation computes this vector exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Beam

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics
open Stiffness.Markov (reindex)
open NonGaussian (betaChi)
open Uniqueness (Realizes)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Strong.Mesh (field)
open Planar.Recovery.Plane.Embedding (translate_field shifting_eval)
open Selection.Network.Eliminate.Origin.Outside (turn turn_apply)
open Selection.Letter.Packet.Field.Annulus (move)
open Thermal.Exclusion.Wall (Observable)
open Thermal.Exclusion.Wall.Separation (Annulus Window)
open Thermal.Exclusion.Detection.Positive.Cross.Phase (part part_le)
open Along (flight)
open Sample.Tilt (offset offset_limit)
open scoped Topology InnerProductSpace

local notation "Ω" => SpinConfiguration 2
variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {Z : Ξ → Field 2}
    {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {M : FieldLaw 2} {z : Spacing → Spacing} {a : ℕ → Spacing}
    {s w t Δ : ℝ} (h : Realizes ν S p u M) (hS : IsRawField S)

open Equator.Rigid.Special.Axis.Dilation.Reality (square square_ae)
open Equator.Rigid.Special.Axis.Purity (carry)
open Equator.Quiet.Level.Disk (scale_keeps scaleField scaleTest)
open Equator.Quiet.Level.Disk.Path (recordStar recordStar_project)
open UniqueCFT.Entropy.Kosaki (complexVector)
open Planar.Recovery.Plane (space project face face_le)
open Planar.Recovery.Plane.Embedding (projection_real subspace lattice lattice_limit)
open Planar.Recovery.Plane.Transport (record tendsto_iff embedded project_field)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Sample.Observed (restore swapped copy re real_copy restore_carry)
open scoped ComplexConjugate

def column (M : FieldLaw 2) (e : Bool) (g f : SpinTest 2) (s w : ℝ) :=
  complexVector ((reading_mem M e g f s w).toLp _)

theorem column_ae (M : FieldLaw 2) (e : Bool) (g f : SpinTest 2) (s w : ℝ) :
    ⇑(column M e g f s w) =ᵐ[M.toMeasure] fun ω => (reading e g f s w ω:ℂ) := by
  let u := (reading_mem M e g f s w).toLp _
  refine (Complex.ofRealCLM.coeFn_compLp' u).trans ?_
  filter_upwards [(reading_mem M e g f s w).coeFn_toLp] with ω hω
  exact congrArg Complex.ofReal hω

def trace (M : FieldLaw 2) (e : Bool) (g f : SpinTest 2) (s w : ℝ) : space M :=
  project M (column M e g f s w)

theorem trace_real (M : FieldLaw 2) (e : Bool) (g f : SpinTest 2) (s w : ℝ) :
    (recordStar M).act (trace M e g f s w) = trace M e g f s w := by
  rw [trace,recordStar_project]
  refine congrArg (project M) (Lp.ext ((square_ae _ _).trans ?_))
  filter_upwards [column_ae M e g f s w] with ω hω
  rw [hω,Complex.conj_ofReal]

theorem trace_re (M : FieldLaw 2) (e : Bool) (g f : SpinTest 2) (s w : ℝ) :
    re M.toMeasure (trace M e g f s w).val =
      (record M.toMeasure zeroRecord_le).starProjection ((reading_mem M e g f s w).toLp _) := by
  let X := (reading_mem M e g f s w).toLp _
  change re M.toMeasure ((subspace M.toMeasure zeroRecord_le).starProjection (complexVector X)) = _
  rw [projection_real]
  let y := (record M.toMeasure zeroRecord_le).starProjection X
  refine Lp.ext ((Complex.reCLM.coeFn_compLpL (complexVector y)).trans ?_)
  filter_upwards [Complex.ofRealCLM.coeFn_compLp' y] with ω hω
  exact congrArg Complex.re hω

theorem trace_scale (hd : Scales M Δ) (r : Spacing)
    (e : Bool) (g f : Annulus 1) (s w : ℝ) :
    (scale_keeps hd r.property).act (trace M e g.val f.val s w) =
      trace M e (Annulus.outward r Δ g).val (Annulus.outward r Δ f).val (r.val*s) (r.val*w) := by
  rw [trace,(scale_keeps hd r.property).act_project,trace]
  refine congrArg (project M) (Lp.ext ?_)
  refine ((scale_keeps hd r.property).lift_ae _).trans
    (((scale_keeps hd r.property).preserving.quasiMeasurePreserving.ae_eq_comp
      (column_ae M e g.val f.val s w)).trans (EventuallyEq.trans ?_ (column_ae ..).symm))
  refine .of_forall fun ω => ?_
  change (character e (ω (scaleTest Δ r.property (slot g.val s)),
    ω (scaleTest Δ r.property (slot f.val w))):ℂ) = _
  rw [slot_scale,slot_scale]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Beam
end
