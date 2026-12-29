module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Contract
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A one-sided growing bound controls all side cuts. Contracting its
coefficient gives a uniform estimate without taking an extremum over
unbounded radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate

open Real Filter
open scoped Topology

variable {F : ℝ → ℝ → ℝ → ℝ} {κ c C D q₀ L B M : ℝ}

private def growing (F : ℝ → ℝ → ℝ → ℝ) (q₀ B M : ℝ) : Prop :=
  ∀ r q : ℝ, 0 < r → 0 < q → q ≤ q₀ →
    F r (r/8) (q*r) ≤ (B + M*(1+r)^(1/5:ℝ))*q^(1/4:ℝ)

private theorem decrease (hk : 1/8 ≤ κ) (hc : 0 < c) (hu : c ≤ 1) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hqc : 2*q₀ ≤ c) (ho : Ordered F) (he : Expansion F κ c C D q₀)
    (hL : 0 < L) (hlog : ∀ q : ℝ, 0 < q → q ≤ 1 → q*(1+|log q|) ≤ L*q^(1/4:ℝ))
    (hB : 0 ≤ B) (hb : factor c C L q₀*B + C*L*D = B)
    (hM : 0 ≤ M) (h : growing F q₀ B M) :
    growing F q₀ B (factor c C L q₀ * (2:ℝ)^(1/5:ℝ) * M) := by
  intro r q hr hq hl
  let U := B + M*(1+2*r)^(1/5:ℝ)
  have hU : 0 ≤ U := by unfold U; positivity
  have hh (u v : ℝ) (hp : 0 < u) (ha : u ≤ 2*r) (hv : 0 < v) (hz : v ≤ q₀) :
      F u (u/8) (v*u) ≤ U*v^(1/4:ℝ) := by
    refine (h u v hp hv hz).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hM)
    exact rpow_le_rpow (by positivity) (add_le_add_right ha _) (by norm_num)
  refine (contract hk hc hu hC hD hqc ho he hr hq hl hU
    (hlog q hq (by linarith only [hl,hqc,hu])) hh).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h₀ := factor_nonneg hc hC hL (hq.trans_le hl)
  have h₁ : (1+2*r)^(1/5:ℝ) ≤ (2:ℝ)^(1/5:ℝ)*(1+r)^(1/5:ℝ) := by
    rw [← mul_rpow zero_le_two (by positivity : 0 ≤ 1+r)]
    exact rpow_le_rpow (by positivity) (by linarith only) (by norm_num)
  unfold U
  linarith only [hb,mul_le_mul_of_nonneg_left h₁ (mul_nonneg h₀ hM)]

/-- The quarter-power coefficient does not depend on the coefficient
in the initial bound. At each iteration the latter is discounted on
all radii and all heights simultaneously. -/
theorem absorb (hk : 1/8 ≤ κ) (hc : 0 < c) (hu : c ≤ 1) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hq : 0 < q₀) (hqc : 2*q₀ ≤ c)
    (hL : 0 < L) (hlog : ∀ q : ℝ, 0 < q → q ≤ 1 → q*(1+|log q|) ≤ L*q^(1/4:ℝ))
    (ht : factor c C L q₀ * (2:ℝ)^(1/5:ℝ) < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ F : ℝ → ℝ → ℝ → ℝ, Ordered F → Expansion F κ c C D q₀ →
      Start F q₀ → Quarter F (1/8) q₀ B := by
  let d := factor c C L q₀
  let t := d * (2:ℝ)^(1/5:ℝ)
  have hd : 0 ≤ d := factor_nonneg hc hC hL hq
  have hsmall : d < 1 :=
    (le_mul_of_one_le_right hd (one_le_rpow one_le_two (by norm_num : (0:ℝ) ≤ 1/5))).trans_lt ht
  let B := C*L*D/(1-d)
  have hB : 0 ≤ B := div_nonneg (by positivity) (sub_nonneg.mpr hsmall.le)
  have hb : factor c C L q₀*B + C*L*D = B := by
    change d*B + C*L*D = B
    have hy : B*(1-d)=C*L*D := div_mul_cancel₀ _ (sub_pos.mpr hsmall).ne'
    linarith only [hy]
  refine ⟨B,hB,fun F ho he hs => ?_⟩
  obtain ⟨M,hM,hm⟩ := hs
  have ht₀ : 0 ≤ t := by unfold t; positivity
  have hi (n : ℕ) : growing F q₀ B (t^n*M) := by
    induction n with
    | zero =>
      rw [pow_zero,one_mul]
      exact fun r q hr hp hl => (hm r q hr hp hl).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) (by positivity))
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact decrease hk hc hu hC hD hqc ho he hL hlog hB hb (by positivity) ih
  intro r q hr hp hl
  have hv := (tendsto_pow_atTop_nhds_zero_of_lt_one ht₀ (show t < 1 from ht)).mul_const M
  have hv' := ((hv.mul_const ((1+r)^(1/5:ℝ))).const_add B).mul_const (q^(1/4:ℝ))
  rw [zero_mul,zero_mul,add_zero] at hv'
  rw [show (1/8:ℝ)*r=r/8 by ring]
  exact ge_of_tendsto hv' (.of_forall fun n => hi n r q hr hp hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate
end
