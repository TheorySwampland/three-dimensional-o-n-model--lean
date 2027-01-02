module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Covector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

/-! If the physical exterior probes agree, all delayed returns agree and so does the full calibrated low-band query. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted

open Network Network.Flow Acceleration
open Network.Eliminate (low)
open Slot (Mass Line)
open Calibration.High (Supply)
open Calibration.Symmetry
open Letter.Period.Magnetic.Initial (Tested)
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Acceleration.Support (Space)
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    (X : Supply κ Q Δ p d u η)
open Calibration.High (positive_causal relay)

theorem query_same {x y : Mass X.F u}
    (hi : Invariant X.F (Flow.value X.F.cost X.F.period_pos X.o η.width))
    (hx : Cube.Same X.h X.o x y) : X.m.Q x = X.m.Q y := by
  have hr (n : ℕ) : X.m.r (X.h.advance n x) = X.m.r (X.h.advance n y) := by
    rw [X.row]
    exact Experiment.Price.same_row X.c (hx.advance hi n)
  have h₀ : Line.move 0 X.m.r ((X.m.a • X.h.positive) (Line.atom x)) =
      Line.move 0 X.m.r ((X.m.a • X.h.positive) (Line.atom y)) := by
    refine BoundedContinuousFunction.ext fun n => ?_
    rw [Line.move_apply,Line.move_apply,sub_zero]
    rcases le_or_gt n 0 with hn|hn
    · rw [(positive_causal X.h X.m.a).before x hn,(positive_causal X.h X.m.a).before y hn]
    obtain ⟨j,rfl⟩ : ∃ j : ℕ, n = (j:ℤ)+1 := ⟨(n-1).toNat,by omega⟩
    rw [(positive_causal X.h X.m.a).single x j,(positive_causal X.h X.m.a).single y j]
    simp only [_root_.smul_apply,map_smul,hr]
  have he : relay X.h X.m.a X.m.v X.m.r x = relay X.h X.m.a X.m.v X.m.r y := by
    simp only [relay,ContinuousLinearMap.comp_apply,h₀]
  simp only [Calibration.High.Panel.Q,Calibration.High.query,
    _root_.neg_apply,ContinuousLinearMap.comp_apply,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted
end
