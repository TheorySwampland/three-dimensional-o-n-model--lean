module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Reciprocal and square root on uniformly positive intervals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Set Real Filter
open Latitude (widths)

variable {ι : Type} {F : Filter ι} {f g : ι → ℝ → ℝ} {s : ι → ℝ}

theorem Positive.sqrt (h : Positive F f) : Positive F (fun i r => √(f i r)) := by
  obtain ⟨c,hc,hf⟩ := h
  refine ⟨√c,by positivity,?_⟩
  filter_upwards [hf] with i hi r hr
  exact Real.sqrt_le_sqrt (hi r hr)

theorem Positive.add (h : Positive F f) (k : Positive F g) :
    Positive F (fun i r => f i r+g i r) := by
  obtain ⟨c,hc,hf⟩ := h
  obtain ⟨d,hd,hg⟩ := k
  refine ⟨c+d,by positivity,?_⟩
  filter_upwards [hf,hg] with i hi hj r hr
  exact add_le_add (hi r hr) (hj r hr)

theorem Positive.event (h : Positive F f) :
    ∀ᶠ i in F, ∀ r ∈ widths, 0 < f i r := by
  obtain ⟨c,hc,hf⟩ := h
  filter_upwards [hf] with i hi r hr
  exact hc.trans_le (hi r hr)

theorem Bound.inv (h : Bound F f) (k : Positive F f) :
    Bound F (fun i r => (f i r)⁻¹) := by
  obtain ⟨A,ha,hf⟩ := h
  obtain ⟨c,hc,hk⟩ := k
  refine ⟨max 1 (max c⁻¹ (A/(c*c))),le_max_left _ _,?_⟩
  filter_upwards [hf,hk] with i hi hj
  constructor
  · intro r hr
    rw [abs_of_pos (inv_pos.mpr (hc.trans_le (hj r hr)))]
    have h₁ := one_div_le_one_div_of_le hc (hj r hr)
    rw [one_div,one_div] at h₁
    exact h₁.trans ((le_max_left ..).trans (le_max_right ..))
  intro r hr t ht
  have hx := hc.trans_le (hj r hr)
  have hy := hc.trans_le (hj t ht)
  rw [Real.dist_eq,show (f i r)⁻¹-(f i t)⁻¹ = (f i t-f i r)/(f i r*f i t) by field_simp,
    abs_div,abs_of_pos (mul_pos hx hy),abs_sub_comm]
  refine (div_le_div₀ (mul_nonneg (zero_le_one.trans ha) (abs_nonneg _)) (diff hi hr ht)
    (mul_pos hc hc) (mul_le_mul (hj r hr) (hj t ht) hc.le hx.le)).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (abs_nonneg _)

theorem Bound.div (h : Bound F f) (k : Bound F g) (p : Positive F g) :
    Bound F (fun i r => f i r / g i r) := by
  simp only [div_eq_mul_inv]
  exact h.mul (k.inv p)

theorem Bound.sqrt (h : Bound F f) (k : Positive F f) :
    Bound F (fun i r => √(f i r)) := by
  obtain ⟨A,ha,hf⟩ := h
  obtain ⟨c,hc,hk⟩ := k
  have hp : 0 < A := zero_lt_one.trans_le ha
  refine ⟨max 1 (max √A (A/√c)),le_max_left _ _,?_⟩
  filter_upwards [hf,hk] with i hi hj
  constructor
  · intro r hr
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt ((le_abs_self _).trans (hi.1 r hr))).trans
      ((le_max_left ..).trans (le_max_right ..))
  intro r hr t ht
  have hx := hc.trans_le (hj r hr)
  have hy := hc.trans_le (hj t ht)
  have hd : 0 < √(f i r)+√(f i t) := by positivity
  have he : √(f i r)-√(f i t) = (f i r-f i t)/(√(f i r)+√(f i t)) := by
    rw [eq_div_iff hd.ne',mul_comm (√_ - √_),← sq_sub_sq,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]
  rw [Real.dist_eq,he,abs_div,abs_of_pos hd]
  refine (div_le_div₀ (by positivity) (diff hi hr ht) (Real.sqrt_pos.mpr hc)
    ((Real.sqrt_le_sqrt (hj r hr)).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (abs_nonneg _)

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
