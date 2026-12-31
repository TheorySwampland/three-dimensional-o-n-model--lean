module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Angle.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Event
public import UniqueCFT.Entropy.StateSymmetry
import Mathlib.Tactic.Ring

/-! The antipodal spin map complements just the first angular digit, including at the endpoints of the half-open intervals. It preserves the free measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even.Sign

open MeasureTheory StatisticalMechanics PhaseDiagram Real
open NonGaussian (betaChi)
open Equator.Plane (Bit digit word)
open Equator.Plane.Bridge (Row hit hit_iff)

def reversal : SpinConfiguration 2 ≃ₜ SpinConfiguration 2 :=
  rotateConfig (LinearIsometryEquiv.neg ℝ)

theorem preserving {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    MeasurePreserving reversal ν.toMeasure ν.toMeasure :=
  ⟨reversal.measurable,congrArg ProbabilityMeasure.toMeasure
    (rotate_free (LinearIsometryEquiv.neg ℝ) hν)⟩

theorem reversal_twice (σ : SpinConfiguration 2) : reversal (reversal σ) = σ :=
  funext fun i => Subtype.ext (neg_neg (σ i).val)

open Equator.Plane.Angle (turn step raise lower)

private theorem half (t : ℝ) (ht : t = step 0 ∨ t = -step 0) (x : Spin 2) :
    turn t x = rotateSpin (LinearIsometryEquiv.neg ℝ) x := by
  have he : (Circle.exp (-(2*π*t)) : ℂ) = -1 := by
    rw [Circle.coe_exp]
    rcases ht with rfl | rfl
    · rw [show -(2*π*step 0) = -π by unfold step; ring,Complex.ofReal_neg,neg_mul,
        Complex.exp_neg_pi_mul_I]
    · rw [show -(2*π*(-step 0)) = π by unfold step; ring,Complex.exp_pi_mul_I]
  apply XY.point.injective
  apply Circle.ext
  rw [turn,XY.point_rotate,Circle.coe_mul,he,neg_one_mul]
  exact (map_neg XY.complexCoord x.val).symm

def toggle (k : ℕ) (a : Bool) : Bool := if k = 0 then !a else a

theorem toggle_twice (k : ℕ) (a : Bool) : toggle k (toggle k a) = a := by
  by_cases h : k = 0 <;> simp [toggle,h]

theorem word_map (σ : SpinConfiguration 2) (i : Bit) :
    word (reversal σ) i = toggle i.2 (word σ i) := by
  let x := σ (Equator.Plane.place i.1)
  change digit i.2 (rotateSpin (LinearIsometryEquiv.neg ℝ) x) = toggle i.2 (digit i.2 x)
  cases h : digit 0 x
  · rw [← half (step 0) (.inl rfl)]
    by_cases hi : i.2 = 0
    · rw [hi,(raise h).1,h]; rfl
    exact ((raise h).2 _ hi).trans (ite_eq_right hi).symm
  · rw [← half (-step 0) (.inr rfl)]
    by_cases hi : i.2 = 0
    · rw [hi,(lower h).1,h]; rfl
    exact ((lower h).2 _ hi).trans (ite_eq_right hi).symm

def row (s : Finset Bit) : Equiv.Perm (Row s) where
  toFun x i := toggle i.val.2 (x i)
  invFun x i := toggle i.val.2 (x i)
  left_inv x := funext fun i => toggle_twice i.val.2 (x i)
  right_inv x := funext fun i => toggle_twice i.val.2 (x i)

theorem hit_map {s : Finset Bit} (x : Row s) :
    hit (row s x) = reversal ⁻¹' hit x := by
  ext σ
  rw [Set.mem_preimage,hit_iff,hit_iff]
  refine forall_congr' fun i => ?_
  rw [word_map]
  change word σ i.val = toggle i.val.2 (x i) ↔ toggle i.val.2 (word σ i.val) = x i
  constructor
  · intro h; rw [h,toggle_twice]
  · intro h; rw [← h,toggle_twice]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even.Sign
end
