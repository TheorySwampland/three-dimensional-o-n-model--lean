module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Survey.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Level
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Count only the strip labels on the three axes. This gives a cubic bound without any dependence on the underlying subdivision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Cost

open Set Metric
open Refined.Cell (strip tile index anchor envelope wide sheets)
open Refined.Boundary (count factor)

variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {u a d C r : ℝ} {D : ι → Set ℂ} {c : ℂ}

theorem last (hu : u ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hc : Section.Axis c)
    (D : ι → Set ℂ) :
    ((Cell.strip (tile (envelope u) D) c d).last:ℝ) ≤ 12/d := by
  refine le_trans ?_ (Nat.floor_le (by positivity : 0 ≤ 12/d))
  apply Nat.cast_le.mpr
  apply Finset.sup_le
  intro S _
  apply Nat.floor_mono
  apply div_le_div_of_nonneg_right _ hd.le
  rw [dist_eq_norm]
  exact (norm_sub_le ..).trans (by linarith only [Cell.anchor_bound hu D S,Section.axis_norm hc])

theorem width (hu : u ∈ Ioo (1:ℝ) 2) (ha : 0 < a) (hd : a ≤ d) (D : ι → Set ℂ) :
    (Plate.width (sheets u d D):ℝ) ≤ 36/a := by
  have hp := ha.trans_le hd
  have h₁ := last (c := 0) hu hp (.inl rfl) D
  have h₂ := last (c := 6) hu hp (.inr (.inl rfl)) D
  have h₃ := last (c := 6*Complex.I) hu hp (.inr (.inr rfl)) D
  unfold Plate.width
  rw [Nat.cast_add,Nat.cast_add]
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans
    ((show 12/d+12/d+12/d = 36/d by ring).trans_le
      (div_le_div_of_nonneg_left (by norm_num) ha hd))

theorem reciprocal (ha : 0 < a) (hs : a ≤ 1) : 1 ≤ 1/a := by
  rw [le_div_iff₀ ha,one_mul]
  exact hs

def leading : ℝ := 3*149^3

theorem cubic (hu : u ∈ Ioo (1:ℝ) 2) (ha : 0 < a) (hs : a ≤ 1) (hd : a ≤ d)
    (D : ι → Set ℂ) :
    factor (Plate.width (sheets u d D)) ≤ leading*(1/a)^3 := by
  let n := Plate.width (sheets u d D)
  have hp := width hu ha hd D
  have hc : 1 ≤ Boundary.count n := by unfold Boundary.count; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hw : Boundary.count n ≤ 149*(1/a) := by
    unfold Boundary.count n
    push_cast
    rw [show (36:ℝ)/a = 36*(1/a) by ring] at hp
    linarith only [hp,reciprocal ha hs]
  have hl : Boundary.count n ≤ Boundary.count n ^ 3 := by simpa using pow_le_pow_right₀ hc (by decide : 1 ≤ 3)
  have hm := pow_le_pow_right₀ hc (by decide : 2 ≤ 3)
  calc
    factor n ≤ 3*Boundary.count n^3 := by unfold factor; linarith only [hl,hm]
    _ ≤ 3*(149*(1/a))^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Boundary.count_pos _).le hw _) (by norm_num)
    _ = leading*(1/a)^3 := by rw [mul_pow,leading,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Cost
end
