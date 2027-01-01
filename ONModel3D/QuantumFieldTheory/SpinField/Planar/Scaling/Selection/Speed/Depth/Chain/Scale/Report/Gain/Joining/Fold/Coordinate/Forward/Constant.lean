module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Forward

/-! The constant coefficient follows the true channel on every finite support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward

open Filter Finset Reference Meet Meet.Reading Meet.Trajectory
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)
open Meet.Detection (signal)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N k s : ℕ} {K : Channel (width m) A} {i : ℤ}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {T : Base ℕ X (Test.Dual A)}

variable [MeasurableSpace A] [BorelSpace A] {z : ℕ → ℤ → Letters A}
    {Q : ∀ s i, Reading.Sample (Test.tests A) (z s i)}
    {u : ℕ → ℤ → Row (Test.tests A) X} {D : Detector A X}

local notation "U" => Meet.Detection.Cylinders.words (Reading.Tests.cylinders (Test.tests A)) (Row.base Q u D) R

theorem original (hR : R s 0 = 0) (x : X) (S : Finset Site) (y : ↥S → A) :
    U i S y s 0 (fun _ => x) = entries (z s i) S y := by
  change signal (Row.base Q u D) R i s 0 (fun _ => x) ((Test.tests A).word S y) = _
  rw [signal,FormalMultilinearSeries.add_apply,_root_.add_apply,
    ContinuousLinearMap.compFormalMultilinearSeries_apply',layer_apply,hR,_root_.zero_apply]
  change ((Q s i).law + 0) _ = _
  rw [add_zero]
  exact (Q s i).law_word S y

theorem constant (hR : R s 0 = 0) (hK : K.push (z s i) = z s (i+1))
    (x : X) (S : Finset Site) (f : (↥S → A) → ℝ) :
    (∑ y, (∑ v, (K.block S y).mass v * f v) * U i (K.support S) y s 0 (fun _ => x)) -
      ∑ v, f v * U (i+1) S v s 0 (fun _ => x) = 0 := by
  simp only [original hR,← hK,K.update,sum_mul,mul_sum]
  rw [sum_comm]
  exact sub_eq_zero.mpr (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward
end
