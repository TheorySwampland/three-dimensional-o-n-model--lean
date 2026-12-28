module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Record.Speed
import Mathlib.Tactic.Linarith

/-! Superlinear growth gives bounded gaps between ordinary records
at the smaller slope. A transfer across each prescribed distance
costs the same constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet

open Filter NonGaussian Budget Threshold StatisticalMechanics.PhaseDiagram
open Scaling.Thermal.Length (X relative)
open Long.Profile (Selected)
open Retain.Record (Prepared)

variable {α H : ℝ}
local notation "ν" => XY.freeState betaChi
local notation "χ" => dyadicLog (X betaChi)

theorem frequent (hα : 0 < α) (hH : 1 ≤ H)
    (hu : ∀ j : ℕ, Charge.Regular (X betaChi) (1+α) H (2^j)) :
    ∃ M : ℕ, ∀ n : ℕ, ∃ v : ℕ, IsRecord χ (1+α/2) v ∧ v ≤ n ∧ n ≤ v+M := by
  obtain ⟨M,hM⟩ := exists_nat_gt (Real.logb 2 H / (α/2))
  have h := (div_lt_iff₀ (half_pos hα)).mp hM
  refine ⟨M,fun n => ?_⟩
  obtain ⟨v,_,hv,hr,hg⟩ := (record_zero χ (1+α/2)).select (Nat.zero_le n)
  have hl := Long.Range.regular_log (ρ := -(1+α)) (boxSum_pos free_at_chi)
    (zero_lt_one.trans_le hH) (v := n) (by rw [neg_neg]; exact hu n) hv
  change χ v - χ n ≤ _ at hl
  refine ⟨v,hr,hv,?_⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_add]
  apply le_of_mul_le_mul_right _ (half_pos hα)
  linarith only [hg,h,hl]

/-- Along a buffered sequence it suffices to know all fixed signed
translates of the small-deficit test at sufficiently late selected sites. -/
theorem prepare {P : ℕ → Prop} (hα : 0 < α) (hα' : α < 1/8) (hH : 1 ≤ H)
    (hu : ∀ j : ℕ, Charge.Regular (X betaChi) (1+α) H (2^j))
    (hs : ∀ v, P v → Selected ν (α/2) v)
    (hq : ∀ a d : ℕ, ∀ ε > (0:ℝ), ∀ᶠ v in atTop,
      P v → Charge.gap ν (2^(v-a+d)) < ε) : Prepared ν (α/2) P := by
  refine ⟨hs,?_,?_⟩
  · intro j k hk ε hε
    obtain ⟨κ,hκ,d,h⟩ := window free_at_chi j k hk hε
    filter_upwards [hq 0 d κ hκ] with v hv hP
    exact h v (by simpa only [Nat.sub_zero] using hv hP)
  obtain ⟨T,hT,ht⟩ := transfer hα hα' hH hu
  obtain ⟨M,hM⟩ := frequent hα hH hu
  refine ⟨T,hT,fun k => ?_⟩
  have good (m : ℕ) : ∀ᶠ v in atTop, P v →
      relative betaChi (v-m) ≤ T * relative betaChi v := by
    obtain ⟨ε,hε,d,h⟩ := ht m
    filter_upwards [hq m d ε hε,eventually_gt_atTop m] with v hv hm hP
    have he := h (v-m) (by omega) (hv hP)
    rwa [Nat.sub_add_cancel hm.le] at he
  filter_upwards [eventually_ge_atTop k,
    (eventually_all_finite (Set.finite_Iic (k+M))).mpr fun m _ => good m] with v hv hh hP
  obtain ⟨i,hi,hiv,hvi⟩ := hM (v-k)
  refine ⟨i,by omega,hi,?_⟩
  have h := hh (v-i) (Set.mem_Iic.mpr (by omega)) hP
  rw [Nat.sub_sub_self (by omega : i ≤ v)] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet
