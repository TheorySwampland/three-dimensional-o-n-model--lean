module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Find

/-! Choose the number of layers before the two radii. A single
integer dilation for all layers loses only a fixed power of two. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock

private theorem select {r n K : ℕ} (l : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ K)
    (h : r * K^(l+2) ≤ n) :
    ∃ m : ℕ, K ≤ m ∧ r * m^(l+2) ≤ n ∧ n ≤ r * (2*m)^(l+2) := by
  let P (m : ℕ) := r * m^(l+2) ≤ n
  let m := Nat.findGreatest P n
  have hm (a : ℕ) (ha : 1 ≤ a) (h₁ : P a) : a ≤ m := by
    have h₂ : a ≤ a^(l+2) := le_self_pow₀ ha (by omega)
    have h₃ := h₂.trans (Nat.le_mul_of_pos_left _ hr)
    exact Nat.le_findGreatest (P := P) (h₃.trans h₁) h₁
  have hK := hm K (by omega) h
  have hs : K ≤ n := hK.trans (Nat.findGreatest_le _)
  refine ⟨m,hK,Nat.findGreatest_spec (P := P) hs h,?_⟩
  have hb : ¬P (m+1) := fun h₁ => (Nat.not_succ_le_self m) (hm _ (by omega) h₁)
  exact (le_of_not_ge hb).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

private theorem large {α β : ℝ} {l m : ℕ} (hβ : 0 ≤ β) (hm : 1 ≤ m)
    (hl : ((l:ℝ) + 2)*β ≤ α*l) {R : ℝ} (hr : 0 ≤ R)
    (h : R ≤ (2*(m:ℝ))^(l+2)) :
    R^β ≤ ((2:ℝ)^(l+2))^β * ((m:ℝ)^α)^l := by
  have ht : 1 ≤ (m:ℝ) := Nat.one_le_cast.mpr hm
  refine (Real.rpow_le_rpow hr h hβ).trans ?_
  rw [mul_pow,Real.mul_rpow (by positivity) (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.rpow_natCast_mul (by positivity),← Real.rpow_mul_natCast (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le ht
  push_cast
  exact hl

theorem choice {α : ℝ} (ha : 2 < α) (K : ℕ) (hk : 2 ≤ K) :
    ∃ (l : ℕ) (β : ℝ), 2 < β ∧ β < 3 ∧ ∀ B : ℝ, 0 ≤ B →
      ∃ M : ℝ, 1 ≤ M ∧ ∀ (r n : ℕ), 1 ≤ r → 2*r ≤ n →
        2 ≤ M*((r:ℝ)/n)^β ∨ ∃ m : ℕ, K ≤ m ∧ r*m^(l+2) ≤ n ∧
          B*((1/(m:ℝ))^α)^l ≤ M*((r:ℝ)/n)^β := by
  obtain ⟨β,hb,hb'⟩ := exists_between (lt_min ha (by norm_num : (2:ℝ) < 3))
  have hβ : 0 ≤ β := by linarith only [hb]
  have hp := sub_pos.mpr (lt_min_iff.mp hb').1
  obtain ⟨l,hl⟩ := exists_nat_gt (2*β/(α-β))
  have hl' : ((l:ℝ)+2)*β ≤ α*l := by linarith only [(div_lt_iff₀ hp).mp hl]
  refine ⟨l,β,hb,(lt_min_iff.mp hb').2,fun B hB => ?_⟩
  let M := max 1 (max (2 * ((K:ℝ)^(l+2))^β) (B * ((2:ℝ)^(l+2))^β))
  refine ⟨M,le_max_left _ _,fun r n hr hn => ?_⟩
  have hx : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hy : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [show (r:ℝ)/n = ((n:ℝ)/r)⁻¹ by rw [inv_div],Real.inv_rpow (by positivity),← div_eq_mul_inv]
  by_cases h : r*K^(l+2) ≤ n
  · obtain ⟨m,hk',hm,hn'⟩ := select l hr hk h
    have h₀ : 1 ≤ m := by omega
    have h₁ : (n:ℝ)/r ≤ (2*(m:ℝ))^(l+2) := by
      rw [div_le_iff₀' hx]
      exact_mod_cast hn'
    have h₂ := large hβ h₀ hl' (by positivity) h₁
    refine Or.inr ⟨m,hk',hm,?_⟩
    rw [one_div,Real.inv_rpow (by positivity),inv_pow,← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    refine (mul_le_mul_of_nonneg_left h₂ hB).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (by positivity)
  left
  have ht : (n:ℝ)/r ≤ (K:ℝ)^(l+2) := by
    rw [div_le_iff₀' hx]
    exact_mod_cast le_of_not_ge h
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ht hβ)
    zero_le_two).trans ((le_max_left ..).trans (le_max_right ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock
