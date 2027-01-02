module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Density
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A removed tuple contains one short chord. Charge a small additional
inverse-distance power at every leg to gain the cutoff at that chord. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Finset
open Atlas (Cell Resolution)
open QFTInfra.Foundation (Point Config)
open scoped Classical

variable {n m : ℕ} {A α σ : ℝ} (s : Resolution) (N : ℕ)

theorem decay (ha : 0 ≤ A) :
    (cutoff s N A)^σ = ((A+8)/(s.N:ℝ))^σ * ((s.b:ℝ)^(-σ))^N := by
  rw [cutoff,Resolution.width,Nat.cast_mul,Nat.cast_pow,← div_div,
    Real.div_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (by positivity),
    mul_comm (N:ℝ), Real.rpow_mul_natCast (by positivity),
    Real.rpow_neg (by positivity),inv_pow,div_eq_mul_inv]

theorem short {x : Config 2 n} (h : mask s N A x ≠ 1) :
    ∃ i, nearest x i ≤ cutoff s N A := by
  by_contra! hn
  exact h (full s N fun i j hij => (hn i).trans_le (nearest_le x hij.symm))

theorem one_chord (hs : 0 ≤ σ) {x : Config 2 n}
    (h : mask s N A x ≠ 1) :
    (∏ i, nearest x i ^ σ) ≤ (cutoff s N A)^σ := by
  obtain ⟨i,hi⟩ := short s N h
  rw [← mul_prod_erase _ _ (mem_univ i)]
  refine le_trans (mul_le_of_le_one_right
    (Real.rpow_nonneg (nearest_nonneg _ _) _) ?_) (Real.rpow_le_rpow (nearest_nonneg _ _) hi hs)
  exact prod_le_one₀ (fun j _ => Real.rpow_nonneg (nearest_nonneg x j) _)
    (fun j _ => Real.rpow_le_one (nearest_nonneg x j) (nearest_upper x j) hs)

theorem trade (α σ : ℝ) {x : Config 2 n} (hx : Function.Injective x) :
    cover α x = (∏ i, nearest x i ^ σ) * cover (α+σ) x := by
  rw [cover,cover,mul_left_comm,majorant,majorant,← prod_mul_distrib]
  refine congrArg (_ * ·) (prod_congr rfl fun i _ => ?_)
  rw [← Real.rpow_add (nearest_pos hx i),show σ + -(α+σ) = -α by ring]

theorem error (ha : 0 ≤ A) (hs : 0 ≤ σ) (α : ℝ)
    {x : Config 2 n} (hx : Function.Injective x) :
    (1-mask s N A x)*cover α x ≤ (cutoff s N A)^σ * cover (α+σ) x := by
  by_cases h : mask s N A x = 1
  · rw [h,sub_self,zero_mul]
    exact mul_nonneg (Real.rpow_nonneg (by unfold cutoff; positivity) _) (cover_nonneg ..)
  refine le_trans (mul_le_of_le_one_left (cover_nonneg ..)
    (sub_le_self _ (bounds s N A x).1)) ?_
  rw [trade α σ hx]
  exact mul_le_mul_of_nonneg_right (one_chord s N hs h) (cover_nonneg ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
