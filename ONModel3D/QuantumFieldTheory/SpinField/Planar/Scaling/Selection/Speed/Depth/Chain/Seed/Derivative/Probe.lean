module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Response
import Mathlib.Tactic.Ring

/-! The logarithmic derivative of a normalized lattice input consists
of the generated test and the correction from the probe norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Critical MeasureTheory NonGaussian Observation
open Speed (spacing)

def input (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily) (p : RealTest)
    (d : Spacing) (j : Fin 2) (f : RealTest) (s : ℝ) (σ : SpinConfiguration 2) : ℝ :=
  d.val * ((probeUnit ν S p (spacing s)).val * sample S j f s σ)

def velocity (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily) (p : RealTest)
    (d : Spacing) (j : Fin 2) (f : RealTest) (s : ℝ) (σ : SpinConfiguration 2) : ℝ :=
  input ν S p d j (generator f) s σ -
    rate (law ν S (probeUnit ν S p) (spacing s)) p * input ν S p d j f s σ

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest} {t : ℝ}

theorem input_derivative (hS : IsRawField S) (d : Spacing) (j : Fin 2) (f : RealTest)
    (ht : 0 < probeNorm ν S p (spacing t)) (σ : SpinConfiguration 2) :
    HasDerivAt (fun s => input ν S p d j f s σ) (velocity ν S p d j f t σ) t := by
  unfold velocity input
  refine (((hasDerivAt_unit hS ht).fun_mul (hasDerivAt_sample j f σ hS t)).const_mul d.val).congr_deriv ?_
  ring

theorem continuousAt_input (hS : IsRawField S) (d : Spacing) (j : Fin 2) (f : RealTest)
    (ht : 0 < probeNorm ν S p (spacing t)) (σ : SpinConfiguration 2) :
    ContinuousAt (Function.uncurry (input ν S p d j f)) (t, σ) := by
  have hfst : ContinuousAt Prod.fst (t, σ) := continuous_fst.continuousAt
  have hu := (hasDerivAt_unit hS ht).continuousAt.comp hfst
  exact continuousAt_const.mul (hu.mul (continuous_sample j f hS).continuousAt)

theorem continuousAt_velocity (hS : IsRawField S) (d : Spacing) (j : Fin 2) (f : RealTest)
    (ht : 0 < probeNorm ν S p (spacing t)) (σ : SpinConfiguration 2) :
    ContinuousAt (Function.uncurry (velocity ν S p d j f)) (t, σ) := by
  have hr : ContinuousAt (fun s => rate (law ν S (probeUnit ν S p) (spacing s)) p) t :=
    (hasDerivAt_word hS ht (fun _ : Fin 2 => 0) ![p, generator p]).continuousAt
  have hfst : ContinuousAt Prod.fst (t, σ) := continuous_fst.continuousAt
  have hs := hr.comp hfst
  exact (continuousAt_input hS d j (generator f) ht σ).sub (hs.mul (continuousAt_input hS d j f ht σ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
end
