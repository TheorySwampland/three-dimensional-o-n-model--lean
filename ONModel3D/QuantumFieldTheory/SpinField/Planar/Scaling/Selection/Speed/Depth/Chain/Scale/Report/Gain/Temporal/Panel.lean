module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Likelihood
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk.Energy

/-! Finite word averages on the very same angular sample at the
initial layer, also for observables extended to any larger cube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal

open Filter MeasureTheory Reference
open Recovery.Layer.Band
open Recovery.Letter (Sensor Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r N M L k : ℕ} {K : Channel (width r) A} {q p : Letters A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Sensor A 0 L}

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem measurable_panel (P : Sensor A 0 L) (f : Word A M → ℝ) :
    Measurable (fun σ => (P.array M σ).mean f) :=
  Finset.measurable_sum _ fun w _ => (P.weight_test w).1.mul measurable_const

omit [MeasurableSingletonClass A] in
theorem panel (ha : ∀ m (w : Word A m), P.mass ν w = entries q (box m) w)
    (f : Word A M → ℝ) :
    (∫ σ, (P.array M σ).mean f ∂ν.toMeasure) = Meet.Mixing.mean q (box M) f := by
  change (∫ σ, ∑ w, P.weight w σ * f w ∂ν.toMeasure) = _
  rw [integral_finsetSum _ (fun w _ => ((P.weight_test w).integrable ν.toMeasure).mul_const _)]
  exact Finset.sum_congr rfl fun w _ =>
    (integral_mul_const _ _).trans (congrArg (· * f w) (ha M w))

theorem enlarged (ha : ∀ m (w : Word A m), P.mass ν w = entries q (box m) w)
    (h : N ≤ M) (f : Word A N → ℝ) :
    (∫ σ, (P.array M σ).mean (fun w => f (Tree.extract h w)) ∂ν.toMeasure) =
      Meet.Mixing.mean q (box N) f := by
  rw [panel ha]
  unfold Meet.Mixing.mean
  rw [← Meet.Bulk.cylinder, ← Meet.Bulk.cylinder]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal
