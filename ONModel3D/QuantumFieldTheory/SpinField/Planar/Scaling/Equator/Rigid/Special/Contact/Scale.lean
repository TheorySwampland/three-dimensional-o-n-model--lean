module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed
import Mathlib.Tactic.Linarith

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Filter Peak.Wall
open Selection.Speed (spacing)

theorem fraction_bounds {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ t in atTop, 2 ≤ initial ρ t ∧ ρ/4 ≤ (spacing t).val * initial ρ t ∧
      (spacing t).val * initial ρ t ≤ ρ := by
  filter_upwards [(tendsto_initial hρ).eventually_ge_atTop 2,
    eventually_ge_atTop (0:ℝ)] with t hi ht
  have hn : Real.exp t / 2 < terminal t :=
    Nat.div_two_lt_floor (Real.one_le_exp_iff.mpr ht)
  have hn' : (terminal t:ℝ) ≤ Real.exp t := Nat.floor_le (Real.exp_pos _).le
  have hm : (initial ρ t:ℝ) ≤ ρ * terminal t :=
    Nat.floor_le (mul_nonneg hρ.le (Nat.cast_nonneg _))
  have hm' : ρ * terminal t < (initial ρ t:ℝ) + 1 := Nat.lt_floor_add_one _
  have hp : (2:ℝ) ≤ initial ρ t := by exact_mod_cast hi
  refine ⟨hi,?_⟩
  simp only [spacing,Real.exp_neg,inv_mul_eq_div]
  rw [le_div_iff₀ (Real.exp_pos t),div_le_iff₀ (Real.exp_pos t)]
  exact ⟨by linarith only [mul_lt_mul_of_pos_left hn hρ,hm',hp],
    hm.trans (mul_le_mul_of_nonneg_left hn' hρ.le)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
