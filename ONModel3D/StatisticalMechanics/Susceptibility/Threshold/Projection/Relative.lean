module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Record
import Mathlib.Tactic.FieldSimp

/-! The terminal exterior norm is used at every smaller physical radius.
The same history controls the initial price and all the intervening
walls, even when the price of the initial reading grows with the row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection

open Filter QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal.Bond (width)

variable {ν : State} {s n : ℕ → ℕ} {X : ℕ → C(SpinConfiguration 2, ℝ)}
    {ρ M c C : ℝ} {i : ℕ} {l : Filter ℕ}

theorem relative (hρ : 0 ≤ ρ) (hc : 0 < c)
    (hs : Tendsto s l atTop) (hn : Tendsto n l atTop)
    (hh : ∀ᶠ i in l, Orbit.History (dyadic ν s X i) 0 (n i) ((2:ℝ)^ρ) c C)
    (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) :
    ∀ᶠ i in l, D ν (X i) (width a (mesh s n i)) / D ν (X i) (width 1 (mesh s n i)) ≤
      ((2:ℝ)^ρ*C) * a^(-ρ) := by
  filter_upwards [hs.eventually_gt_atTop 0,hh,relative_radius s hn ha] with i hi h hmi
  have ht : 0 < width 1 (mesh s n i) := by
    rw [width_mesh]
    positivity
  have hd := record_positive hc h
  have hu : width a (mesh s n i) ≤ width 1 (mesh s n i) := by
    rw [width_scaled]
    exact mul_le_of_le_one_left ht.le ha'
  have hb := record_envelope hρ hi h _ hmi hu
  rw [width_scaled a] at hb ⊢
  rw [Real.mul_rpow ha.le ht.le] at hb
  rw [Real.rpow_neg ha.le]
  rw [div_le_iff₀ hd]
  apply le_of_mul_le_mul_left _ (mul_pos (Real.rpow_pos_of_pos ha ρ) (Real.rpow_pos_of_pos ht ρ))
  exact hb.trans_eq (by field_simp)

theorem width_le (u : ℕ) : width 1 u ≤ u := by
  rw [width,one_mul]
  exact div_le_self (Nat.cast_nonneg _) (by norm_num)

theorem terminal_le (hρ : 0 ≤ ρ) (ν : State) (Y : C(SpinConfiguration 2,ℝ)) (u : ℕ) :
    (width 1 u)^ρ * D ν Y (width 1 u) ≤ (u:ℝ)^ρ * D ν Y (width 1 u) := by
  have h : 0 ≤ width 1 u := by rw [width]; positivity
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h (width_le _) hρ) (norm_nonneg _)

theorem initial_price {x : ℝ} (hρ : 0 ≤ ρ) (hM : 0 ≤ M)
    (hi : x ≤ M * (((2:ℝ)^ρ)^(n i) * dyadic ν s X i (n i))) :
    (s i:ℝ)^ρ * x ≤ M * ((mesh s n i:ℝ)^ρ * D ν (X i) (width 1 (mesh s n i))) := by
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (s i:ℝ)^ρ)).trans ?_
  rw [mul_left_comm,← dyadic_height,← width_mesh s n i]
  exact mul_le_mul_of_nonneg_left (terminal_le hρ _ _ _) hM

theorem history_price (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hs : 0 < s i)
    (h : Orbit.History (dyadic ν s X i) 0 (n i) ((2:ℝ)^ρ) c C)
    (x : ℝ) (hl : (s i:ℝ) ≤ x) (hu : x ≤ width 1 (mesh s n i)) :
    x^ρ * D ν (X i) x ≤ ((2:ℝ)^ρ * C) *
      ((mesh s n i:ℝ)^ρ * D ν (X i) (width 1 (mesh s n i))) :=
  (record_envelope hρ hs h _ hl hu).trans
    (mul_le_mul_of_nonneg_left (terminal_le hρ _ _ _) (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection
end
