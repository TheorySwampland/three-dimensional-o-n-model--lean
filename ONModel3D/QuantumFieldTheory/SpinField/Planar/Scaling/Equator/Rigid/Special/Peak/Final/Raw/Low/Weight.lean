module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polynomial dependence of the screened angular weight on the
radius. Both moving points are allowed to grow with that radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Raw.Radial (Data)
open scoped Topology

variable {d : Data} {u R ℓ : ℝ} {x v : Point 2}


variable {s τ Y Z k a H D C J K ε A A' : ℝ} {m : ℕ}
open Raw.Radial (Variables speed length amount reserve budget)
open Raw.Radial.Data (rate decay)

variable {q r L W : ℝ}

theorem amount_le (h : Variables L u q r) (hr : 1 ≤ r) :
    amount r u q ≤ 48*r^5 := by
  have hp := h.positive
  have hv := h.fast
  have hs := h.slow
  have hg : 0 ≤ Radial.thin (r*speed u q) := by unfold Radial.thin; positivity
  have hh := one_pos.trans_le (Radial.reserve_one hp.le)
  have he : reserve r ≤ 2*r :=
    (rpow_le_self_of_one_le (le_add_of_nonneg_right hp.le)
      (by norm_num : (1/20:ℝ) ≤ 1)).trans (by linarith only [hr])
  have ha : 1+r*speed u q ≤ 2*r := by
    linarith only [hr,mul_le_of_le_one_right hp.le hs]
  have ht := mul_le_mul (pow_le_pow_left₀ (by positivity) ha 3)
    (pow_le_one₀ hv.le hs (n := 3)) (by positivity) (by positivity)
  have hq := h.nonneg
  have hj := div_le_self (by positivity :
      0 ≤ (1+r*speed u q)^3 * speed u q^3 * r)
    (le_add_of_nonneg_right (by positivity : 0 ≤ u^2*q))
  exact (mul_le_mul (mul_le_mul (hj.trans (mul_le_mul_of_nonneg_right ht hp.le)) he
    hh.le (by positivity)) (h.peripheral hr) hg (by positivity)).trans_eq (by ring)

theorem weight_le (e : Raw.Radial.Region s u R x) (hs : s ≤ 1) (hr : 20 ≤ R) :
    Radial.weight s u R x ≤ 10^70*R^5 := by
  have hv := e.variables
  have hh := e.amount_bound
  rw [length,width_one e.curve hs,div_one] at hv hh
  have ht := (amount_le hv (by linarith only [hr,e.radial.1])).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) e.radial.2 5)
      (by norm_num))
  refine hh.trans ((mul_le_mul_of_nonneg_left ht
    (by norm_num : (0:ℝ) ≤ (10^20)^3)).trans ?_)
  linarith only [pow_pos e.positive 5]

def multiplier (C : ℝ) (m : ℕ) := 10^70*((21:ℝ)^2)^C * (10^10:ℝ)^m

theorem multiplier_pos (C : ℝ) (m : ℕ) : 0 < multiplier C m := by
  unfold multiplier
  positivity

theorem angular (e : Raw.Radial.Region s u R x) (hs : s ≤ 1) (hr : 20 ≤ R)
    (hl : 0 < ℓ) (hc : 1 ≤ C) (m : ℕ) :
    Radial.weight s u R x * shield C ℓ R m ≤ multiplier C m * R^(5+2*C)/ℓ^m := by
  have hp := e.positive
  have hh := mul_le_mul_of_nonneg_right (weight_le e hs hr) (shield_pos hp hl C m).le
  refine hh.trans ?_
  have hc' := rpow_le_rpow (sq_nonneg (1+20*R))
    (pow_le_pow_left₀ (by positivity) (by linarith only [hr] : 1+20*R ≤ 21*R) 2)
    (zero_le_one.trans hc)
  rw [mul_pow,mul_rpow (by positivity) (by positivity)] at hc'
  have he := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ (10^10:ℝ)^m)) (pow_pos hl m).le)
    (by positivity : 0 ≤ 10^70*R^5)
  refine he.trans_eq ?_
  rw [rpow_add hp,rpow_mul hp.le,show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,rpow_natCast,
    show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,rpow_natCast]
  unfold multiplier
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
