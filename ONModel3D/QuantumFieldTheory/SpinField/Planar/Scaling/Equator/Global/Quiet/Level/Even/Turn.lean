module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Reflected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Product
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Stack.Trace
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Laplace.Energy

/-! The doubled, turned source is again a limit of nonnegative readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even

open Critical Filter MeasureTheory
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff Matrix

variable {Q : FieldLaw 2} {c Δ θ : ℝ}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {X Y : Lp ℝ 2 Q.toMeasure}

theorem Positive.add (hx : Positive hu X) (hy : Positive hu Y) : Positive hu (X + Y) := by
  obtain ⟨f,hf,ht⟩ := hx
  obtain ⟨g,hg,hs⟩ := hy
  exact ⟨fun n => f n + g n,fun n x => add_nonneg (hf n x) (hg n x),
    (ht.add hs).congr fun _ => (Condition.Laplace.reading_add hu _ _).symm⟩

theorem Positive.tilt (hx : Positive hu X)
    (hr : MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure) :
    Positive hu (Lp.compMeasurePreserving _ hr X) := by
  obtain ⟨f,hf,ht⟩ := hx.compact
  let g := fun n => fun x : Point 2 => f n (tiltMatrix (-θ) *ᵥ x)
  have hc (n) : HasCompactSupport (g n) :=
    (hf n).1.comp_homeomorph (tiltPoint (-θ))
  have hs (n) : ContDiff ℝ ∞ (g n) :=
    ((f n).smooth ⊤).comp (Matrix.mulVecLin (tiltMatrix (-θ))).toContinuousLinearMap.contDiff
  let J := Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) _ hr
  exact ⟨fun n => (hc n).toSchwartzMap (hs n),fun n x => (hf n).2 _,
    ((J.continuous.tendsto X).comp ht).congr fun n => Stack.reading_tilt hu hr fun _ => rfl⟩

theorem Positive.turn (hx : Positive hu X)
    (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure) :
    Positive hu (Refined.Quarter.turn ht hr X) :=
  (hx.add (hx.mirror hr)).tilt (ht _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even
