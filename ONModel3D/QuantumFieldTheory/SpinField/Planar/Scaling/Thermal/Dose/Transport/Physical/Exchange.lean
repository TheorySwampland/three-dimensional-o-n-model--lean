module

public import UniqueCFT.Geometry.Wedge.Flow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Three one-parameter groups with the fixed points zero, one and infinity
on a line are pairwise affine. One exchange at the common vertex one gives
the exchange of the translation with its opposite at the origin. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Geometry.Wedge
open Real (exp log)

/-- The dilation fixes zero and infinity, the translation infinity, the
opposite translation zero, the edge group zero and one, and the last shift one. -/
structure Triangle {G : Type*} [Group G] (l u k m s : Flow G) : Prop where
  up : ∀ t v, l t * u v = u (exp t * v) * l t
  down : ∀ t w, l t * k w = k (exp (-t) * w) * l t
  left : ∀ t, m t = k (1 - exp (-t)) * l t
  right : ∀ t, u 1 * l (-t) * u (-1) = m t * s (1 - exp (-t))
  edge : ∀ t a, m t * s a = s (exp t * a) * m t

namespace Triangle

variable {G : Type*} [Group G] {l u k m s : Flow G} (h : Triangle l u k m s)
include h

theorem near (t : ℝ) : u 1 * l t * u (-1) = l t * u (exp (-t) - 1) := by
  have he := h.up t (exp (-t))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at he
  rw [← he, mul_assoc, ← u.add, sub_eq_add_neg]

theorem cross {a b t : ℝ} (hr : 1 - exp (-b) = exp t * (1 - exp (-a))) :
    u 1 * l (-b) * u (-1) * m t = m (b + t - a) * (u 1 * l (-a) * u (-1)) := by
  rw [h.right, h.right, hr, mul_assoc, ← h.edge, ← mul_assoc, ← m.add, ← mul_assoc, ← m.add,
    sub_add_cancel]

private theorem collect (a b c d x y : ℝ) :
    l a * (k x * l b * (l c * u y)) * l d =
      k (exp (-a) * x) * u (exp (a + b + c) * y) * l (a + b + c + d) := by
  have h₁ : l b * (l c * u y) = u (exp (b + c) * y) * l (b + c) := by
    rw [← h.up, l.add, mul_assoc]
  rw [mul_assoc (k x), h₁, ← mul_assoc, h.down, mul_assoc (k _) (l a), ← mul_assoc (l a) (u _),
    h.up, mul_assoc (k _), mul_assoc (u _), ← l.add, mul_assoc (k _), mul_assoc (u _), ← l.add,
    ← mul_assoc (exp a), ← Real.exp_add, ← add_assoc a b c]

private theorem small {v w : ℝ} (hv : 0 < 1 + v) (hw : 0 < 1 - w) (hz : 0 < 1 + v * w) :
    u v * k w = k (w / (1 + v * w)) * u ((1 + v * w) * v) * l (2 * log (1 + v * w)) := by
  have hb := Real.exp_log hv
  have ht : exp (-(-log (1 - w))) = 1 - w := by rw [neg_neg, Real.exp_log hw]
  have hs := Real.exp_log hz
  have hu : u v = l (log (1 + v)) * (u 1 * l (-log (1 + v)) * u (-1)) := by
    rw [h.near, neg_neg, hb, add_sub_cancel_left, ← mul_assoc, ← l.add, add_neg_cancel, l.zero,
      one_mul]
  have hk : k w = m (-log (1 - w)) * l (log (1 - w)) := by
    rw [h.left, ht, sub_sub_cancel, mul_assoc, ← l.add, neg_add_cancel, l.zero, mul_one]
  have hc := h.cross (a := log (1 + v) - log (1 + v * w)) (b := log (1 + v))
    (t := -log (1 - w)) (by
      rw [Real.exp_neg, hb, Real.exp_neg (log (1 - w)), Real.exp_log hw, neg_sub, Real.exp_sub,
        hs, hb]
      field_simp
      ring)
  have hm := h.left (log (1 + v) + -log (1 - w) - (log (1 + v) - log (1 + v * w)))
  have hn := h.near (-(log (1 + v) - log (1 + v * w)))
  have hx : exp (-log (1 + v)) *
      (1 - exp (-(log (1 + v) + -log (1 - w) - (log (1 + v) - log (1 + v * w))))) =
      w / (1 + v * w) := by
    rw [show -(log (1 + v) + -log (1 - w) - (log (1 + v) - log (1 + v * w))) =
      log (1 - w) - log (1 + v * w) by ring, Real.exp_sub, Real.exp_log hw, hs, Real.exp_neg, hb]
    field_simp
    ring
  have hy : exp (log (1 + v) + (log (1 + v) + -log (1 - w) - (log (1 + v) - log (1 + v * w))) +
      -(log (1 + v) - log (1 + v * w))) *
      (exp (-(-(log (1 + v) - log (1 + v * w)))) - 1) = (1 + v * w) * v := by
    rw [show log (1 + v) + (log (1 + v) + -log (1 - w) - (log (1 + v) - log (1 + v * w))) +
      -(log (1 + v) - log (1 + v * w)) = log (1 + v * w) + log (1 + v * w) - log (1 - w) by ring,
      neg_neg, Real.exp_sub, Real.exp_sub, Real.exp_add, Real.exp_log hw, hs, hb]
    field_simp
    ring
  rw [hu, hk, mul_assoc, ← mul_assoc _ (m _), hc, hm, hn, ← mul_assoc, ← mul_assoc,
    mul_assoc _ _ (l _ * u _), h.collect, hx, hy]
  congr 2
  ring

/-- The exchange of the two opposite translations. -/
theorem exchange {v w : ℝ} (hz : 0 < 1 + v * w) :
    u v * k w = k (w / (1 + v * w)) * u ((1 + v * w) * v) * l (2 * log (1 + v * w)) := by
  obtain ⟨r, hr, hv, hw⟩ : ∃ r : ℝ, 0 < r ∧ 0 < 1 + r * v ∧ 0 < 1 - w / r := by
    rcases le_or_gt 0 v with hv | hv
    · refine ⟨|w| + 1, by positivity, by positivity, ?_⟩
      rw [sub_pos, div_lt_one (by positivity)]
      exact (le_abs_self w).trans_lt (lt_add_one _)
    rcases le_or_gt w 0 with hw | hw
    · have hp : 0 < 1 - v := by linarith
      refine ⟨(1 - v)⁻¹, inv_pos.mpr hp, ?_, ?_⟩
      · rw [show 1 + (1 - v)⁻¹ * v = (1 - v)⁻¹ by field_simp; ring]
        exact inv_pos.mpr hp
      · have := div_nonpos_of_nonpos_of_nonneg hw (inv_pos.mpr hp).le
        linarith
    · have hp : 0 < -v := neg_pos.mpr hv
      have hq : w < (-v)⁻¹ := by
        rw [lt_inv_comm₀ hw hp, inv_eq_one_div, lt_div_iff₀ hw]
        linarith
      refine ⟨(w + (-v)⁻¹) / 2, by positivity, ?_, ?_⟩
      · have he : -v * (-v)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
        have := mul_lt_mul_of_pos_left hq hp
        nlinarith
      · rw [sub_pos, div_lt_one (by positivity)]
        linarith
  have he := Real.exp_log hr
  have hp : r * v * (w / r) = v * w := by field_simp
  have hh := small h hv hw (by rwa [hp])
  rw [hp] at hh
  have hu : u v = l (-log r) * u (r * v) * l (log r) := by
    rw [h.up, Real.exp_neg, he, inv_mul_cancel_left₀ hr.ne', mul_assoc, ← l.add, neg_add_cancel,
      l.zero, mul_one]
  have hk : k w = l (-log r) * k (w / r) * l (log r) := by
    rw [h.down, neg_neg, he, mul_div_cancel₀ _ hr.ne', mul_assoc, ← l.add, neg_add_cancel,
      l.zero, mul_one]
  calc
    _ = l (-log r) * (u (r * v) * k (w / r)) * l (log r) := by
      rw [hu, hk]
      simp only [mul_assoc]
      rw [← mul_assoc (l (log r)) (l (-log r)), ← l.add, add_neg_cancel, l.zero, one_mul]
    _ = _ := by
      rw [hh]
      have h₁ := h.down (-log r) (w / r / (1 + v * w))
      have h₂ := h.up (-log r) ((1 + v * w) * (r * v))
      rw [neg_neg, he] at h₁
      rw [Real.exp_neg, he] at h₂
      have e₁ : r * (w / r / (1 + v * w)) = w / (1 + v * w) := by field_simp
      have e₂ : r⁻¹ * ((1 + v * w) * (r * v)) = (1 + v * w) * v := by field_simp
      rw [e₁] at h₁
      rw [e₂] at h₂
      rw [← mul_assoc (l _), ← mul_assoc (l _), h₁, mul_assoc (k _) (l _), h₂, mul_assoc (k _),
        mul_assoc (u _), mul_assoc (k _), mul_assoc (u _), ← l.add, ← l.add, ← mul_assoc]
      congr 2
      ring

/-- The same exchange with half of the dilation on each side. -/
theorem balanced {v w : ℝ} (hz : 0 < 1 + v * w) :
    u v * k w = l (log (1 + v * w)) * k w * u v * l (log (1 + v * w)) := by
  rw [h.exchange hz, h.down, mul_assoc (k _) (l _), h.up, Real.exp_neg, Real.exp_log hz]
  simp only [mul_assoc]
  rw [← l.add, two_mul, div_eq_inv_mul]

end Triangle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
