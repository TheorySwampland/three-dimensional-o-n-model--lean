module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Comparison.Margin.Trace
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Slab
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Concentrate

/-! Time reflection preserves each heated law and fixes the centered magnetic slab tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier

open Critical Filter MeasureTheory QFTInfra.Foundation
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component zeroRecord_le)
open Selection.Letter.Packet.Field.Annulus (move move_add move_zero measurable_move)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Margin (slabTime slabTest)
open Reheat.Axis.Surface.Lift (Cut Steps Wick Positive act observe observeNeg)
open scoped Topology ContDiff InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Selection.Meet.Restart.Tagged.Omit (internal spatial)
open Selection.Letter.Packet.Field.Plane (reflect)

/-- Pullback across the initial plane preserves the heated field law. -/
theorem mirror_preserving (hS : IsRawField S) (hQ : Q ∈ family S) :
    MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure := by
  obtain ⟨b,a,z,h⟩ := hQ
  have := OrderedPhase.fieldLaw_t2Space 2
  have hc : Continuous zeroMirror := ((internal reflect.2).precomp ℝ).continuous.comp
    ((spatial reflect.1).precomp ℝ).continuous

  refine ⟨hc.measurable,?_⟩
  suffices he : Q.map zeroMirror = Q from congrArg ProbabilityMeasure.toMeasure he
  refine tendsto_nhds_unique_of_eventuallyEq
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.field.1 hc) h.field.1
    (.of_forall fun n => ?_)
  let ν := XY.freeState (b n)
  have hm : MeasurePreserving Recovery.Plane.Sample.turn ν.toMeasure ν.toMeasure :=
    Stiffness.Markov.mirror_preserving (Surface.Plane.positive (b n)) (Surface.Plane.phase (b n)) 0 0
  let F := Recovery.Strong.Mesh.field S (fun _ => z n) (a n)
  have hF : Measurable F := (lattice_scaled hS (fun _ => z n) (a n)).1
  have he : zeroMirror ∘ F = F ∘ Recovery.Plane.Sample.turn :=
    funext fun σ => (Recovery.Plane.Sample.mirror hS (fun _ => z n) (a n) σ).symm
  change (ν.map F).map zeroMirror = ν.map F
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hc.measurable hF,he,← Measure.map_map hF hm.measurable,hm.map_eq]

open Critical.Rotation (Plane)

theorem slab_even (n : ℕ) (s : ℝ) : slabTime n (-s) = slabTime n s :=
  ContDiffBump.normed_neg (μ := volume) (Margin.timeBump n) s

theorem slab_mirror (n : ℕ) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Collision.Mirror.reflect 0 (slabTest n hf hc) = slabTest n hf hc := by
  apply SchwartzMap.ext
  intro x
  have he : Reading.event (Collision.Mirror.point 0 x) = (-(Reading.event x).1,(Reading.event x).2) := by
    refine Prod.ext ?_ ?_
    · change Collision.Mirror.point 0 x 0 = -x 0
      simp [Collision.Mirror.point_apply]
    ext i
    change Collision.Mirror.point 0 x i.succ = x i.succ
    simp [Collision.Mirror.point_apply]
  rw [Collision.Mirror.reflect_apply]
  simp only [slabTest,Reading.test_apply,Margin.slab,he,slab_even]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier
end
