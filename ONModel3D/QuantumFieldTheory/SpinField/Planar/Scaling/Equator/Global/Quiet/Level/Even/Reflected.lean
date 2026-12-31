module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Zero.Mirror

/-! Reflection preserves the positive cone by reflection of its approximating tests. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even

open Critical Filter MeasureTheory
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ : ℝ}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {X : Lp ℝ 2 Q.toMeasure}

theorem Positive.mirror (hx : Positive hu X)
    (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure) :
    Positive hu (Lp.compMeasurePreserving _ hr X) := by
  obtain ⟨f,hf,ht⟩ := hx
  refine ⟨fun n => Collision.Mirror.reflect 0 (f n),fun n x => ?_,?_⟩
  · rw [Collision.Mirror.reflect_apply]
    exact hf _ _
  let J := Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) _ hr
  refine ((J.continuous.tendsto X).comp ht).congr fun n => ?_
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ hr).trans
    ((hr.quasiMeasurePreserving.ae_eq_comp (reading_ae hu (f n))).trans ?_)
  refine (EventuallyEq.of_eq ?_).trans (reading_ae hu _).symm
  funext w
  change c * zeroMirror w (componentTest 0 (f n)) =
    c * w (componentTest 0 (Collision.Mirror.reflect 0 (f n)))
  exact congrArg (c * ·) (zeroMirror_component w 0 (f n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even
