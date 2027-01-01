module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Composition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Bias
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read a word at the original law without dividing by its mass.
The constant coefficient is the sampled law, while each positive
coefficient is read by the same dual evaluation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate

open Filter Finset Reference Meet Meet.Reading Meet.Trajectory
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)
open Meet.Detection (signal)
open PowerSeries WordJet
open Marginal
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m N s : ℕ} {D : Detector A X} {i : ℤ}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {T : Base ℕ X (Test.Dual A)}

section

omit [TopologicalSpace A] [DiscreteTopology A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]

def reading (U : Reference.Expansion ℕ A X) (s : ℕ) (x : X) (f : Reverse.Test A N) : Direction :=
  PowerSeries.mk fun d => ∑ y, f y * U (box N) y s d (fun _ => x)

theorem reading_single (U : Reference.Expansion ℕ A X) (s : ℕ) (x : X)
    (z : Recovery.Letter.Word A N) :
    reading U s x (Pi.single z 1) =
      PowerSeries.mk (fun d => U (box N) z s d (fun _ => x)) := by
  ext n
  rw [reading,coeff_mk,coeff_mk,sum_eq_single_of_mem z (mem_univ _)]
  · rw [Pi.single_eq_same,one_mul]
  intro y _ hy
  rw [Pi.single_eq_of_ne hy,zero_mul]

end

variable (T R)

omit [MeasurableSpace A] [BorelSpace A] in
theorem reading_succ (x : X) (f : Reverse.Test A N) (j : ℕ) :
    coeff (j+1) (reading ((Test.tests A).cylinders.words T R i) s x f) =
      Window.evaluate N f (Kernel.functional (layer (R s)) i (j+1) (fun _ => x)) := by
  rw [reading,coeff_mk]
  have hi := congrArg (fun q : X [×(j+1)]→L[ℝ] ℝ => q (fun _ => x))
    (Window.coeff_eq (b := T) (r := R) s i N f j)
  simp only [Window.coefficient,_root_.sum_apply,_root_.smul_apply,smul_eq_mul] at hi
  exact hi

omit [MeasurableSpace A] [BorelSpace A] in
theorem reading_zero (x : X) (f : Reverse.Test A N) (hR : R s 0 = 0) :
    coeff 0 (reading ((Test.tests A).cylinders.words T R i) s x f) =
      T.law s i ((Test.tests A).expand (box N) f) := by
  rw [reading,coeff_mk,Ancestor.expansion,signal,FormalMultilinearSeries.add_apply,
    _root_.add_apply,ContinuousLinearMap.compFormalMultilinearSeries_apply',
    layer_apply,hR,_root_.zero_apply]
  change (T.law s i + 0) _ = _
  rw [add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate
end
