module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Dyadic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common outer threshold for all target precisions on a shell.
The reference box may be smaller than the outer radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale

open Filter NonGaussian Threshold

variable {ν : State} {α C L F : ℝ} {B R j : ℕ}

theorem Selected.compare (s : Selected ν α C L R j) (hν : IsFreeBoundaryState betaChi ν)
    (hr : B ≤ R) (hb : boxSum ν R ≤ F * boxSum ν B) :
    precision α ν R (2^j) / boxSum ν R ≤ 2 * C^2 * (L / boxSum ν B) ∧
    L / boxSum ν B ≤ F * (precision α ν R (2^j) / boxSum ν R) := by
  have hx := boxSum_pos hν B
  have hy := boxSum_pos hν R
  have hp : 0 ≤ L := zero_le_two.trans s.large
  constructor
  · rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) s.price hx (boxSum_mono hν hr)
  · rw [← mul_div_assoc,div_le_div_iff₀ hx hy]
    exact (mul_le_mul s.reached hb hy.le (hp.trans s.reached)).trans_eq (by ring)

theorem Growth.interval (a : Growth ν α C) (p : ℕ) :
    ∃ l : ℕ, ∀ᶠ u : ℝ in atTop, ∀ᶠ B : ℕ in atTop, ∀ R : ℕ, B ≤ R →
      ∀ L : ℝ, u ≤ L → L ≤ u^3 →
        ∃ j, Selected ν α C L R j ∧ ratio R j ≤ u^l ∧ ratio R j ^ p ≤ B := by
  obtain ⟨l,hl⟩ := exists_nat_ge (4/α)
  obtain ⟨v,hv⟩ := eventually_atTop.mp a.select
  refine ⟨l,?_⟩
  filter_upwards [eventually_ge_atTop v,eventually_ge_atTop 1,eventually_ge_atTop (2*C^2)]
    with u hu h₁ h₂
  filter_upwards [eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop a.pos).eventually_ge_atTop (C * u^3)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((u^l)^p)] with B hb hc ht R hr L hL hl'
  have hx := (mul_le_mul_of_nonneg_left hl' a.constant_pos.le).trans
    (hc.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hr) a.pos.le))
  obtain ⟨j,hj⟩ := hv L (hu.trans hL) R (hb.trans hr) hx
  have hp := zero_lt_one.trans hj.one
  have hz := zero_le_one.trans h₁
  have hN : ratio R j ≤ u^l := by
    apply (Real.rpow_le_rpow_iff hp.le (by positivity) a.pos).mp
    refine hj.upper.trans ((mul_le_mul h₂ hl' (zero_le_two.trans hj.large) hz).trans ?_)
    rw [← pow_succ',← Real.rpow_natCast_mul hz,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h₁
      (by push_cast; exact (div_le_iff₀ a.pos).mp hl)
  exact ⟨j,hj,hN,(pow_le_pow_left₀ hp.le hN p).trans ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
