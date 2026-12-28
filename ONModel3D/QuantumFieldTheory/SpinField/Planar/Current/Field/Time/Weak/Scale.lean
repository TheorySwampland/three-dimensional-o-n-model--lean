module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Expense
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Transfer the field cap and the time price between two scales.
The sliding bound recovers one power of the scale ratio in the
price after the windows have been summed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak

open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Critical (slidingConstant)
open Scaling.Thermal.Length.Weak (level level_slide)
open Twist.Row

variable {t s : ℕ} {e H ε u f M : ℝ}

theorem scale_cap (ht : 1 ≤ t) (hs : t ≤ s) (hε : 0 < ε) (he : 0 < e)
    (h₁ : ε⁻¹^2 * slidingConstant ≤ (s:ℝ)/t)
    (h₂ : 2*slidingConstant/e ≤ (s:ℝ)/t)
    (hu : 0 < u) (hf : 0 < f) (h : f ≤ level betaChi s * Real.sqrt u) :
    f ≤ ε * level betaChi t * Real.sqrt u ∧ f^2/u ≤ e/2*density t := by
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (ht.trans hs)
  have hb : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨betaChi_pos,le_rfl⟩
  have hl := level_slide hb ht hs ((le_div_iff₀ ht').mp h₁)
  refine ⟨h.trans (mul_le_mul_of_nonneg_right ((inv_mul_le_iff₀ hε).mp hl)
    (Real.sqrt_nonneg _)),?_⟩
  have hh : f^2/u ≤ density s := by
    apply (div_le_iff₀ hu).mpr
    refine (pow_le_pow_left₀ hf.le h 2).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt hu.le,density]
  have hr : density s * ((s:ℝ)/t) ≤ slidingConstant * density t :=
    Jump.level_ratio hb ht hs
  have hc : slidingConstant ≤ e/2 * ((s:ℝ)/t) := by
    linarith only [(div_le_iff₀ he).mp h₂]
  refine hh.trans (le_of_mul_le_mul_right ?_ (div_pos hs' ht'))
  exact hr.trans ((mul_le_mul_of_nonneg_right hc (density_pos ht).le).trans_eq (by ring))

theorem scale_price (ht : 1 ≤ t) (hs : t ≤ s) (he : 0 < e)
    (hH : 0 ≤ H) (hf : 0 ≤ f) (hm : 0 ≤ M) (B : ℕ) :
    let K := (s:ℝ)/t
    686*K^3*(8*(H+343)*K^B*f*unit t/(e/2*density t))*M ≤
      (686*8*(H+343)/(e/2)*slidingConstant)*K^(B+2)*f*M/density s*unit t := by
  intro K
  have hk : 0 ≤ K := by unfold K; positivity
  have hd := density_pos ht
  have hs' := density_pos (ht.trans hs)
  have hu := unit_pos ht
  have hr : K / density t ≤ slidingConstant / density s := by
    rw [div_le_div_iff₀ hd hs',mul_comm K]
    exact Jump.level_ratio ⟨betaChi_pos,le_rfl⟩ ht hs
  let A := 686*8*(H+343)/(e/2)*K^(B+2)*f*M*unit t
  have hA : 0 ≤ A := by unfold A; positivity
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hr hA).trans_eq ?_)
  · unfold A
    rw [pow_add]
    field_simp
  unfold A
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak
