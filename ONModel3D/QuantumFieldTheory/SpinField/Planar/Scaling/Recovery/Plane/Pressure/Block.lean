module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Lower
import Mathlib.Tactic.Linarith

/-! Both bounds on a block increment use the same free graph and the same critical angle estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open LayerBridge.Twist
open Stress.Fixed.Construction.WallGate
open XY.Current (internalBonds mem_internal)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]

open Stress.Fixed.Construction (cubeWall)

theorem upper (p : Site →+ T) (c : T) (r : ℕ) (A : Finset T) (hr : 1 ≤ r)
    (hp : Set.InjOn p (↑(box (5*r)) : Set Site)) {C : ℝ}
    (h : Angle.UniformCross (box (4*r)) (box (r+1)) (cubeWall (4*r)) C) :
    value p (A ∪ patch p c r) - value p A ≤ change p c r A + 2*C^2 := by
  let B := A ∪ patch p c r
  have hsub : Set.InjOn p (↑(box (4*r)) : Set Site) :=
    hp.mono (show box (4*r) ⊆ box (5*r) from Angle.box_le_box (by omega))
  let E := fun D => retained p c (box (4*r)) D
  have he (D) := total_pos (center r) (E D)
  have hp' (D) := partition_pos p D
  have hi := Real.log_le_log (div_pos (hp' B) (he B)) (ratio c A hr hsub h)
  rw [Real.log_div (hp' B).ne' (he B).ne',
    Real.log_mul (Real.exp_pos _).ne' (div_pos (hp' A) (he A)).ne',
    Real.log_exp,Real.log_div (hp' A).ne' (he A).ne'] at hi
  change value p B - price p c r B ≤ 2*C^2 + (value p A - price p c r A) at hi
  unfold change
  dsimp only [B] at hi
  linarith only [hi]


theorem comparisons (ht : Current.BoundedTwist) : ∃ K : ℝ, 0 ≤ K ∧ Comparisons K := by
  obtain ⟨C,hC⟩ := wall_uniform ht
  refine ⟨2*C^2, mul_nonneg zero_le_two (sq_nonneg _), ?_⟩
  intro B _ _ _ p c r A hr hp
  exact ⟨lower p c r A hr hp,upper p c r A hr hp (hC r hr)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure
end
