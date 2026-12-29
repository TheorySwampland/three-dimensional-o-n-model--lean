module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Derivative.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Derivative.Probe

/-! The entrance derivative table is evaluated on the actual spin
state. Its velocity includes the variation of the probe unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Critical Filter MeasureTheory Reference Recovery.Letter
open UniqueCFT.Report (Law)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {I A : Type} [Fintype A] [Fintype I]

def windows (f : I → RealTest) (V : Finset Site)
    (Y : Fin 2 → RealTest → ℝ → Ω → ℝ) (t : ℝ) (σ : Ω) : ↥V → Tag.Vector I :=
  fun i k => Y k.2 (shifted i.val (f k.1)) t σ

def response (ν : ProbabilityMeasure Ω) (S : LatticeFamily) (p : RealTest)
    (c : Spacing) (f : I → RealTest) (T : Tag.Vector I → Law A) (t : ℝ) : Table A :=
  fun V x => ∫ σ, fderiv ℝ (weight T V x)
    (windows f V (input ν S p c) t σ)
    (windows f V (velocity ν S p c) t σ) ∂ν.toMeasure

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest} {t : ℝ}

theorem entries_derivative (hS : IsRawField S) (c : Spacing)
    (f : I → RealTest) (T : Tag.Vector I → Law A)
    (hT : ∀ a, Continuous fun y => (T y).mass a)
    (h : ∀ a y, AnalyticAt ℝ (fun z => (T z).mass a) y)
    (ht : 0 < probeNorm ν S p (Speed.spacing t)) (V : Finset Site) (x : ↥V → A) :
    HasDerivAt (fun s => entries ((Meet.Restart.Vector.reader f T hT).sensor.draw
      ((law ν S (probeUnit ν S p) (Speed.spacing s)).map (fun ω => c.val • ω))) V x)
      (response ν S p c f T t V x) t := by
  simp_rw [entries_weight T V x hS p c]
  apply test_derivative (u := windows f V (input ν S p c))
    (v := windows f V (velocity ν S p c)) (analytic_weight T V x h)
  filter_upwards [(Observation.hasDerivAt_norm hS ht).continuousAt.tendsto.eventually_const_lt ht]
    with r hr σ
  refine ⟨continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun k => ?_,
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun k => ?_,
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun k => ?_⟩
  · exact continuousAt_input hS c k.2 (shifted i.val (f k.1)) hr σ
  · exact continuousAt_velocity hS c k.2 (shifted i.val (f k.1)) hr σ
  exact input_derivative hS c k.2 (shifted i.val (f k.1)) hr σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
end
