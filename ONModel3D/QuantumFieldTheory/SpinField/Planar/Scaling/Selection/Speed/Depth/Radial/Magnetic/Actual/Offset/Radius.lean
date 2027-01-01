module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fit a power-sized test around an exponentially displaced
site into the common ranges used for substitution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset

open Filter Real Meet
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside)
open Critical.Cut (box_subset)

theorem bounds (B : ℕ) :
    ∃ H : ℕ, B ≤ H ∧ ∀ (a : ℕ → ℝ) (s : ℕ), 1 ≤ window a s →
      ∀ N : ℕ, (N:ℝ) ≤ window a s^B →
        N ≤ room H (length a s) ∧
        ⌊exp (B*window a s)⌋₊ ≤ spread H (length a s) ∧
        ((⌊exp (B*window a s)⌋₊+N : ℕ):ℝ) ≤ exp (H*window a s) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨K,hK⟩ := exists_nat_gt ((B:ℝ)/log 2)
  let H := max K (B+1)
  have h : B+1 ≤ H := le_max_right ..
  refine ⟨H,Nat.le_of_succ_le h,fun a s hs N hN => ?_⟩
  have ht := zero_le_one.trans hs
  have hm : (N:ℝ) ≤ exp (B*window a s) := by
    rw [exp_natCast_mul]
    exact hN.trans (pow_le_pow_left₀ ht (by linarith only [add_one_le_exp (window a s)]) _)
  have hf := Nat.floor_le (exp_pos (B*window a s)).le
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ (room_mono (Nat.le_of_succ_le h) _)
    apply (Nat.cast_le (α := ℝ)).mp
    rw [room,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    exact hN.trans (pow_le_pow_left₀ ht ((Nat.le_ceil _).trans
      (le_add_of_nonneg_left zero_le_one)) B)
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [spread_cast]
    have ht' : (B:ℝ) ≤ H*log 2 :=
      ((div_lt_iff₀ hl).mp hK).le.trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (le_max_left _ _)) hl.le)
    exact hf.trans (exp_le_exp.mpr (mul_le_mul ht' (Nat.le_ceil _) ht
      ((Nat.cast_nonneg B).trans ht')))
  rw [Nat.cast_add]
  have ht' : 2 ≤ exp (window a s) := by linarith only [add_one_le_exp (window a s),hs]
  refine le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (show (B:ℝ)+1 ≤ H by exact_mod_cast h) ht))
  rw [add_mul,one_mul,exp_add]
  linarith only [hm,hf,mul_le_mul_of_nonneg_left ht' (exp_pos (B*window a s)).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
