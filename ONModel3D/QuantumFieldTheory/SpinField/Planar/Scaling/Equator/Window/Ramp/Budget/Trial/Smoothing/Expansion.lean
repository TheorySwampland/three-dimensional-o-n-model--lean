module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Definition
import Mathlib.Tactic.Ring

/-! The missing coefficient at zero is exactly the centered
high difference. Averaging over the smallest cube is the identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing

open Finset StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

variable {b s : ℕ}

theorem row (b : ℕ) (u : Site) (f : Site → ℝ) :
    (∑ k ∈ range b, coefficient b k * f ((k+1) • u)) =
      f 0 - (-1:ℝ)^b * ((fwdDiff u)^[b] f) 0 := by
  have he : (-1:ℝ)^b * (-1)^b = 1 := by
    rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  rw [fwdDiff_iter_eq_sum_shift,sum_range_succ']
  simp only [zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_natCast,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,
    zero_smul,zero_add,coefficient]
  rw [mul_add,← mul_assoc _ _ (f 0),he,one_mul]
  simp only [mul_sum,neg_mul,mul_assoc,sum_neg_distrib]
  ring

theorem expansion (b s : ℕ) (f : Site → ℝ) :
    K b s f = ((box (s-1)).card:ℝ)⁻¹ *
      ∑ u ∈ box (s-1), (f 0 - (-1:ℝ)^b * ((fwdDiff u)^[b] f) 0) := by
  simp only [K,w,mul_assoc,← row,Finset.sum_mul]
  rw [← mul_sum,sum_comm]
  congr 1
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have h : (box (b*s)).filter (· ∈ copies s k) = copies s k := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp fun hx => copies_subset s (mem_range.mp hk) hx)
  simp only [ite_mul,zero_mul]
  rw [← sum_filter,h,copies,sum_image (copies_injective k).injOn]

theorem centered (b : ℕ) (hs : 1 ≤ s) (f : Site → ℝ) :
    K b s f - f 0 =
      ((box (s-1)).card:ℝ)⁻¹ *
        ∑ u ∈ box (s-1), (-((-1:ℝ)^b)) * ((fwdDiff u)^[b] f) 0 := by
  rw [expansion,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_sub,
    inv_mul_cancel_left₀ (card_pos hs).ne']
  simp only [neg_mul,sum_neg_distrib,mul_neg]
  ring

theorem unit (hb : 1 ≤ b) (f : Site → ℝ) : K b 1 f = f 0 := by
  apply sub_eq_zero.mp
  rw [centered _ (le_refl _),sum_eq_zero,mul_zero]
  intro u hu
  have h : u = 0 := by
    ext i
    have := (box_mem_iff ..).mp hu i
    change u i = 0
    omega
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  simp [h,Function.iterate_succ_apply',fwdDiff]

theorem constant (hb : 1 ≤ b) (hs : 1 ≤ s) (c : ℝ) :
    K b s (fun _ => c) = c := by
  apply sub_eq_zero.mp
  rw [centered _ hs,sum_eq_zero,mul_zero]
  intro u _
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  have h (i : ℕ) : (fwdDiff u)^[i] (fun _ : Site => (0:ℝ)) = fun _ => 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih,fwdDiff_const]
  rw [Function.iterate_succ_apply,fwdDiff_const,h,mul_zero]

theorem sum (hb : 1 ≤ b) (hs : 1 ≤ s) :
    (∑ x ∈ box (b*s), w b s x) = 1 := by
  simpa only [K,mul_one] using constant hb hs 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing
end
