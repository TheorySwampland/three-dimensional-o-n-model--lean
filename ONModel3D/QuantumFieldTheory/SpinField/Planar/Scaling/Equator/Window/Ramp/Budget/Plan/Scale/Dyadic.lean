module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Precision
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! The first dyadic radius reaching a prescribed precision. No
monotonicity of the charge quotient is used. Only the single factor
paid on halving the previous radius enters the overshoot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale

open Filter

structure Selected (ν : State) (α C L : ℝ) (R j : ℕ) : Prop where
  large : 2 ≤ L
  inner : 2^(j+1) ≤ R
  reached : L ≤ precision α ν R (2^j)
  first : ∀ i : ℕ, j < i → 2^i ≤ R → precision α ν R (2^i) < L
  price : precision α ν R (2^j) ≤ 2 * C^2 * L
  lower : L ≤ ratio R j
  upper : ratio R j ^ α ≤ 2 * C^2 * L

variable {ν : State} {α C L : ℝ} {R j p : ℕ}

theorem Selected.one (s : Selected ν α C L R j) : 1 < ratio R j :=
  one_lt_two.trans_le (s.large.trans s.lower)

theorem Selected.bound (s : Selected ν α C L R j) (ha : 0 < α) :
    ratio R j ≤ (2 * C^2 * L)^α⁻¹ := by
  have hp := zero_lt_one.trans s.one
  exact (Real.le_rpow_inv_iff_of_pos hp.le
    ((Real.rpow_nonneg hp.le _).trans s.upper) ha).mpr s.upper

theorem Selected.radius (s : Selected ν α C L R j) (ha : 0 < α)
    (hR : ((2 * C^2 * L)^α⁻¹)^p ≤ R) : ratio R j ^ p ≤ R :=
  (pow_le_pow_left₀ (zero_lt_one.trans s.one).le (s.bound ha) p).trans hR

namespace Growth

variable (a : Growth ν α C)
include a

private theorem greatest (hR : 1 ≤ R) (hr : C * L ≤ (R:ℝ)^α) :
    ∃ j : ℕ, 2^j ≤ R ∧ L ≤ precision α ν R (2^j) ∧
      ∀ i : ℕ, j < i → 2^i ≤ R → precision α ν R (2^i) < L := by
  classical
  let P (i : ℕ) := 2^i ≤ R ∧ L ≤ precision α ν R (2^i)
  have h₀ : P 0 := by
    have hh := (a.precision_bound le_rfl hR).1
    rw [Nat.cast_one,div_one] at hh
    rw [show P 0 = (2^0 ≤ R ∧ L ≤ precision α ν R (2^0)) from rfl,pow_zero]
    exact ⟨hR,le_of_mul_le_mul_left (hr.trans hh) a.constant_pos⟩
  let j := Nat.findGreatest P R
  have hj : P j := Nat.findGreatest_spec (Nat.zero_le R) h₀
  refine ⟨j,hj.1,hj.2,fun i hi hi' => lt_of_not_ge fun h => ?_⟩
  exact Nat.findGreatest_is_greatest hi ((Nat.lt_two_pow_self (n := i)).le.trans hi') ⟨hi',h⟩

/-- The outer threshold is explicit once the target precision has
absorbed all fixed constants. -/
theorem select :
    ∀ᶠ L : ℝ in atTop, ∀ R : ℕ, 1 ≤ R → C * L ≤ (R:ℝ)^α → ∃ j, Selected ν α C L R j := by
  obtain ⟨z,hz⟩ := eventually_atTop.mp (a.eventual_profile (epsilon_pos a.pos) le_rfl)
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (C^2 * max 2 z)]
    with L hL ht R hR hr
  obtain ⟨j,hj,hp,hfirst⟩ := a.greatest hR hr
  have hj' : 1 ≤ (2:ℕ)^j := one_le_pow₀ one_le_two
  have hu := (a.precision_bound hj' hj).2
  rw [← ratio_eq] at hu
  have hm := le_of_mul_le_mul_left (ht.trans (hp.trans hu)) (sq_pos_of_pos a.constant_pos)
  have hn : 2 ≤ ratio R j := (le_max_left ..).trans hm
  have hn' := one_lt_two.trans_le hn
  have hd : 2^(j+1) ≤ R := by
    rw [ratio_eq,le_div_iff₀ (by positivity)] at hn
    rw [pow_succ']
    exact_mod_cast hn
  have hb := (hz _ ((le_max_right ..).trans hm) _ hj').m_bound
  have he := precision_dyadic a.free α hn'
  have hprice : precision α ν R (2^j) ≤ 2 * C^2 * L := by
    have hf := hfirst (j+1) (by omega) hd
    rw [pow_succ'] at hd hf
    rw [← precision_mul a.free α (show 1 ≤ 2*2^j by omega) R, mul_comm _ L]
    exact mul_le_mul hf.le (a.double hj')
      (precision_pos a.free α hj' (hj'.trans (by omega))).le (by linarith only [hL])
  refine ⟨j,⟨hL,hd,hp,hfirst,hprice,?_,?_⟩⟩
  · exact hp.trans (he.trans_le (Real.rpow_le_self_of_one_le hn'.le hb.2))
  · exact (Real.rpow_le_rpow_of_exponent_le hn'.le hb.1).trans (he.symm.trans_le hprice)

/-- Arbitrarily large fixed length powers fit inside the outer box. -/
theorem dyadic (p : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ᶠ R : ℕ in atTop,
      ∃ j, Selected ν α C L R j ∧ ratio R j ^ p ≤ R := by
  filter_upwards [a.select] with L hl
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop a.pos).eventually_ge_atTop (C * L)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (((2 * C^2 * L)^α⁻¹)^p)] with R hR hr hp
  obtain ⟨j,hj⟩ := hl R hR hr
  exact ⟨j,hj,hj.radius a.pos hp⟩

end Growth

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
end
