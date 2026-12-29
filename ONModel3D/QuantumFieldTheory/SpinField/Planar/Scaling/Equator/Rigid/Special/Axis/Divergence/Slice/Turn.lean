module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Complex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Zero.Mirror
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Zero.Mirror
import Mathlib.Tactic.Ring

/-! The Euclidean reflection in the plane at time b. It exchanges the times
s and 2b - s of a time-zero reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Recovery.Plane (space stationary vacuum vacuum_ae mirror_preserving fixed_complex)
open Margin.Sequence (Reading)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroRecord)
open Selection.Letter.Packet.Field.Annulus (move move_add)
open scoped Topology

theorem move_mirror (s : ℝ) (w : Field 2) :
    move (Pi.single 0 s) (zeroMirror w) = zeroMirror (move (Pi.single 0 (-s)) w) := by
  apply ContinuousLinearMap.ext
  intro f
  change zeroMirror w (SchwartzMap.compSubConstCLM ℝ (Pi.single 0 s) f) = _
  rw [Selection.Letter.Packet.Field.Plane.zeroMirror_apply,
    Selection.Letter.Packet.Field.Plane.zeroMirror_apply]
  change w _ = w (SchwartzMap.compSubConstCLM ℝ (Pi.single 0 (-s)) _)
  apply congrArg w
  apply SchwartzMap.ext
  intro x
  simp only [SchwartzMap.compSubConstCLM_apply,Selection.Letter.Packet.Field.Plane.mirror_test_apply,
    Selection.Letter.Packet.Field.Plane.point_zero]
  apply congrArg f
  funext i
  rw [Pi.sub_apply,Collision.Mirror.point_apply,Collision.Mirror.point_apply]
  cases i using Fin.cases with
  | zero => simp; ring
  | succ i => simp

/-- Reflection of the field in the plane at time b. -/
def turn (b : ℝ) (w : Field 2) : Field 2 := zeroMirror (move (Pi.single 0 (2*b)) w)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))

include hν hS ha hl

theorem turn_preserving (b : ℝ) : MeasurePreserving (turn b) Q.toMeasure Q.toMeasure :=
  (mirror_preserving hν hS hl).comp (stationary hν hS ha hl (Pi.single 0 (2*b)))

include hn in
theorem turn_reading (B : Reading Q zeroRecord) (b s : ℝ) :
    (fun w => B.value (move (Pi.single 0 s) (turn b w))) =ᵐ[Q.toMeasure]
      fun w => B.value (move (Pi.single 0 (2*b-s)) w) := by
  let x := B.multiplier (vacuum Q)
  have hx : ⇑x.val =ᵐ[Q.toMeasure] fun w => (B.value w : ℂ) := by
    filter_upwards [B.multiplier_apply (vacuum Q),vacuum_ae Q] with w h₁ h₂
    rw [h₁,h₂,mul_one]
  have hm := mirror_preserving hν hS hl
  have hf : (fun w => B.value (zeroMirror w)) =ᵐ[Q.toMeasure] B.value := by
    have h := fixed_complex hν hS ha hl hn x
    filter_upwards [Lp.coeFn_compMeasurePreserving x.val hm,hm.quasiMeasurePreserving.ae_eq_comp hx,hx]
      with w h₁ h₂ h₃
    have h₄ : (Lp.compMeasurePreservingₗᵢ ℂ zeroMirror hm x.val) w = x.val w := by rw [h]
    exact Complex.ofReal_injective ((h₂.symm.trans (h₁.symm.trans h₄)).trans h₃)
  filter_upwards [(stationary hν hS ha hl (Pi.single 0 (2*b-s))).quasiMeasurePreserving.ae_eq_comp hf]
    with w hw
  rw [turn,move_mirror,move_add,← Pi.single_add,neg_add_eq_sub]
  exact hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice
end
