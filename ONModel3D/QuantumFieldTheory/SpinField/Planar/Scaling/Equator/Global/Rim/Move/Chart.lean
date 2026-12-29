module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Move.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Cap.Line
import Mathlib.Tactic.Linarith

/-! The two poses of the same horizontal strip in a common sloped frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move

open MeasureTheory Set Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump
open Arm.Slot (charge charge_eq)

variable {r t w h : ℝ} {z : ℂ}

def lineAt (t : ℝ) : Flat.Cap.Line := ⟨0,0,t⟩

def above (t w h : ℝ) := (lineAt t).place ⁻¹' Flat.bar w h

def below (t w h : ℝ) := (fun z => -(lineAt t).place z) ⁻¹' innerBar w h

theorem window_above (t w h : ℝ) : Sweep.Window (above t w h) :=
  preimage_window (lineAt t).rigid (Flat.window_bar ..)

theorem window_below (t w h : ℝ) : Sweep.Window (below t w h) :=
  preimage_window (lineAt t).rigid.negative (window_inner ..)

theorem lower_iff (t : ℝ) (z : ℂ) :
    ((lineAt t).place z).im < 0 ↔ z.im < t*z.re := by
  change (lineAt t).normal z * (lineAt t).stretch < 0 ↔ _
  rw [← zero_mul (lineAt t).stretch,mul_lt_mul_iff_left₀ (lineAt t).stretch_pos,
    (lineAt t).normal_neg]
  simp [Flat.Cap.Line.height,lineAt]

theorem above_side (hz : z ∈ above t w h) : t*z.re ≤ z.im :=
  le_of_not_gt fun h' => hz.2.1.not_gt ((lower_iff t z).mpr h')

theorem below_side (hz : z ∈ below t w h) : z.im < t*z.re :=
  (lower_iff t z).mp (neg_pos.mp (show 0 < -((lineAt t).place z).im from
    by
      rw [← Complex.neg_im]
      change -(lineAt t).place z ∈ Flat.bar w h ∩ {u : ℂ | 0 < u.im} at hz
      exact hz.2))

theorem re_bound (t : ℝ) (z : ℂ) :
    |((lineAt t).place z).re| ≤ |z.re| + |t| * |z.im| ∧
    |z.re| ≤ |((lineAt t).place z).re| + |t| * |((lineAt t).place z).im| := by
  let P := lineAt t
  have hr : P.along z * P.stretch * P.stretch = z.re + t*z.im := by
    have hs : P.stretch^2 = 1+t^2 := P.stretch_sq
    have hx : z.re = P.along z - t * P.normal z := by
      simpa [P,lineAt] using P.recover_re z
    have hy : z.im = t * P.along z + P.normal z := by
      simpa [P,lineAt] using P.recover_im z
    rw [mul_assoc,← sq,hs]
    linarith only [hx,congrArg (t * ·) hy]
  constructor
  · change |P.along z * P.stretch| ≤ _
    refine (le_mul_of_one_le_right (abs_nonneg _) P.stretch_one).trans ?_
    rw [← abs_of_pos P.stretch_pos,← abs_mul,abs_of_pos P.stretch_pos,hr]
    exact (abs_add_le ..).trans_eq (by rw [abs_mul])
  have hr' : z.re = P.along z - t * P.normal z := by
    simpa [P,lineAt] using P.recover_re z
  conv_lhs => rw [hr']
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  exact add_le_add (by
    change |P.along z| ≤ |P.along z * P.stretch|
    rw [abs_mul,abs_of_pos P.stretch_pos]
    exact le_mul_of_one_le_right (abs_nonneg _) P.stretch_one)
    (mul_le_mul_of_nonneg_left (by
      change |P.normal z| ≤ |P.normal z * P.stretch|
      rw [abs_mul,abs_of_pos P.stretch_pos]
      exact le_mul_of_one_le_right (abs_nonneg _) P.stretch_one) (abs_nonneg _))

theorem coord_bound (t : ℝ) (z : ℂ) :
    |((lineAt t).place z).im| ≤ |z.im| + |t| * |z.re| ∧
    |z.im| ≤ |t| * |((lineAt t).place z).re| + |((lineAt t).place z).im| ∧
    |z.im - t*z.re| ≤ |((lineAt t).place z).im| * (lineAt t).stretch := by
  let P := lineAt t
  have hx : z.im - t*z.re = (P.normal z * P.stretch) * P.stretch := by
    rw [mul_assoc,← sq,P.stretch_sq,Flat.Cap.Line.normal]
    dsimp [P,lineAt,Flat.Cap.Line.height]
    rw [sub_zero,zero_add,div_mul_cancel₀ _ (by positivity)]
  have hn : |z.im - t*z.re| = |P.normal z * P.stretch| * P.stretch := by
    rw [hx,abs_mul,abs_of_pos P.stretch_pos]
  refine ⟨?_,?_,hn.le⟩
  · change |P.normal z * P.stretch| ≤ _
    refine (le_mul_of_one_le_right (abs_nonneg _) P.stretch_one).trans ?_
    rw [← hn]
    exact (abs_sub ..).trans_eq (by rw [abs_mul])
  have hi : z.im = t * P.along z + P.normal z := by
    simpa [P,lineAt] using P.recover_im z
  conv_lhs => rw [hi]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  change _ ≤ |t| * |P.along z * P.stretch| + |P.normal z * P.stretch|
  rw [abs_mul (P.along z),abs_mul (P.normal z),abs_of_pos P.stretch_pos]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (abs_nonneg _) P.stretch_one) (abs_nonneg _))
    (le_mul_of_one_le_right (abs_nonneg _) P.stretch_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move
end
