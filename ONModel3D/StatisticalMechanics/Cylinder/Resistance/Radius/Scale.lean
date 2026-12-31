module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Range
import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Scale
import ONModel3D.StatisticalMechanics.Cylinder.Radial.Control
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
import Mathlib.Tactic

/-! One lower bound for the total field places every logarithmic radius
inside the block window. The same widths work for the local charts. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius

open Filter
open Sign (Space period)
open QuantumFieldTheory.SpinField.Critical.Cut (box_subset)

variable {c C₀ : ℝ} {A : ℕ} {cap : ℕ+ → ℝ}

theorem scale (r : ℕ) [NeZero r] (hc : 0 < c) (hC : 0 < C₀) (hA : 0 < A)
    (hcap : ∀ᶠ L in Shape.widths, cap L ≤ wide L) :
    ∃ C > (0:ℝ), ∀ᶠ L in Shape.widths, ∀ h : ℝ, 0 < h →
      h * Fintype.card (Space r L) ∈ Set.Icc (C * Real.log L.val) (cap L) →
      h ≤ 1 ∧ 1 ≤ h * Fintype.card (Space r L) ∧
      C₀ * Real.log L.val ≤ h * Fintype.card (Space r L) ∧
      ∀ s : ℕ, (s:ℝ) ≤ 64 * Real.log L.val →
        ((A*s:ℕ):ℝ) ≤ c * min (h * Fintype.card (Space r L)) (Real.sqrt L.val) ∧
        Set.InjOn (period r L) (box (7*s) : Set Site) := by
  let C := C₀ + 1 + (A:ℝ) * 64 / c
  have hd : 0 < (A:ℝ) * 64 / c := by positivity
  have he : 1 ≤ C := by unfold C; linarith only [hd,hC]
  have hp := one_pos.trans_le he
  have hk : C₀ ≤ C := by unfold C; linarith only [hd]
  have hu : (A:ℝ)*64 ≤ C*c :=
    (div_le_iff₀ hc).mp (by unfold C; linarith only [hC])
  refine ⟨C,hp,?_⟩
  filter_upwards [hcap,Depletion.eventual_small r one_pos,Depletion.eventual_chart r 128,
    (Real.tendsto_log_atTop.comp Skew.width_limit).eventually_ge_atTop 1,
    Radial.log_le hp one_pos (by norm_num : (0:ℝ) < 1/2)]
    with L hL hsmall hj hl hs h _ hh
  change 1 ≤ Real.log L.val at hl
  have hl' := zero_le_one.trans hl
  rw [one_mul,← Real.sqrt_eq_rpow] at hs
  refine ⟨hsmall h (hh.2.trans hL),(one_le_mul_of_one_le_of_one_le he hl).trans hh.1,
    (mul_le_mul_of_nonneg_right hk hl').trans hh.1,fun s hn => ⟨?_,?_⟩⟩
  · rw [Nat.cast_mul]
    calc
      _ ≤ (A:ℝ) * (64 * Real.log L.val) := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)
      _ ≤ c * (C * Real.log L.val) := by
        rw [← mul_assoc,← mul_assoc,mul_comm c]
        exact mul_le_mul_of_nonneg_right hu hl'
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_min hh.1 hs) hc.le
  have h₂ : ((2*s:ℕ):ℝ) ≤ 128 * Real.log L.val := by
    push_cast
    linarith only [hn]
  exact (hj _ h₂).mono (Finset.coe_subset.mpr (box_subset (by omega)))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius
