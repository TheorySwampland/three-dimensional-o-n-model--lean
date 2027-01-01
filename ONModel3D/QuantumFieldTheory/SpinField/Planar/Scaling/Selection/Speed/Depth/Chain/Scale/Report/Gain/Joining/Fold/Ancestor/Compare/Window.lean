module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Region
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One unit of extra exponential width covers the translated table, its exterior and the base table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open scoped Classical

open Filter Meet Real
variable {l : Filter ℕ} {a : ℕ → ℝ} {H D L t : ℝ}

open Chain.Scale.Report.Gain.Carrier.Balance (move_inside)
open Reference

theorem extend_window (ha : PositiveScale l a) (B : ℕ) :
    ∀ᶠ s in l, ((1+4*⌈exp (B*window a s)⌉₊:ℕ):ℝ) ≤
      exp (((B+1:ℕ):ℝ)*window a s) := by
  filter_upwards [ha.window_top.eventually_ge_atTop 8] with s hs
  have h₀ : 1 ≤ exp (B*window a s) :=
    one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have h₁ := (Nat.ceil_lt_add_one (exp_pos (B*window a s)).le).le
  have h₂ : 9 ≤ exp (window a s) := by linarith [add_one_le_exp (window a s)]
  push_cast
  rw [add_mul,one_mul,exp_add]
  exact le_trans (by linarith only [h₀,h₁] :
    1+4*(⌈exp (B*window a s)⌉₊:ℝ) ≤ exp (B*window a s)*9)
    (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le)

theorem translated_box {e : Site} (hv : ‖e‖ ≤ 1) (N : ℕ) :
    StatisticalMechanics.move e (box (4*N)) ⊆ box (1+4*N) := by
  apply move_inside _ le_rfl
  simpa only [Critical.mem_box_norm,Nat.cast_one] using hv

theorem wider_offset {i : ℤ} {B : ℕ} (hL : 1 ≤ L) (hi : (i.natAbs:ℝ) ≤ B*L) :
    (i.natAbs:ℝ) ≤ ((B+1:ℕ):ℝ)*L := by
  push_cast
  linarith

theorem test_sheet {N : ℕ} (hN : ((1+4*N:ℕ):ℝ) ≤ t) :
    ((4*N:ℕ):ℝ) ≤ t ∧ 1 ≤ t := by
  push_cast at hN ⊢
  constructor <;> linarith [(Nat.cast_nonneg (α := ℝ) N)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
