module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Derivative.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Derivative.Transfer

/-! The full directional derivative at a restart is pushed through
the very same private block channel at each successive level. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Critical Filter MeasureTheory Reference Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)

variable {A I : Type} [Fintype A] [Fintype I] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {s : ℝ} {m : ℕ}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem curve_derivative (hS : IsRawField S) (c : Spacing)
    (f : I → RealTest) (T : Tag.Vector I → Law A)
    (hT : ∀ a, Continuous fun y => (T y).mass a)
    (h : ∀ a y, AnalyticAt ℝ (fun z => (T z).mass a) y)
    (K : Channel (width m) A) (k : ℕ) (D : Detector A X)
    (ht : 0 < probeNorm ν S p (Speed.spacing (s - Real.log (width m) * k))) :
    HasDerivAt (fun r => D.read (curve ν S p c (Meet.Restart.Vector.reader f T hT) K k r))
      (D.eval (K.advance^[k] (response ν S p c f T (s - Real.log (width m) * k)))) s := by
  let U := Meet.Restart.Vector.reader f T hT
  let Y := fun r => U.sensor.draw
    ((law ν S (probeUnit ν S p) (Speed.spacing r)).map (fun ω => c.val • ω))
  let t := s - Real.log (width m) * k
  have hd := detector_derivative (Y := Y) (q := response ν S p c f T t)
    K k (entries_derivative hS c f T hT h ht) D
  have hs : HasDerivAt (fun r => r - Real.log (width m) * k) 1 s :=
    (hasDerivAt_id' s).sub_const _
  simpa only [Function.comp_def,one_smul,curve,Y,U,t] using hd.scomp s hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
