module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Exchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The conjugation of the interval between zero and one reverses the two
shifts of that interval. In the coordinate of the symmetric interval it
exchanges the two opposite translations and inverts the dilation. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Geometry.Wedge
open Real (exp log)

namespace Triangle

variable {G : Type*} [Group G] {l u k m s : Flow G} (h : Triangle l u k m s)
include h

omit h in
private theorem cell {w w' v v' t t' : ℝ} (hw : w = w') (hv : v = v') (ht : t = t') :
    k w * u v * l t = k w' * u v' * l t' := by rw [hw, hv, ht]

/-- The product of two elements in triangular coordinates. -/
theorem mul_cell {w v t w' v' t' : ℝ} (hz : 0 < 1 + v * (exp (-t) * w')) :
    k w * u v * l t * (k w' * u v' * l t') =
      k (w + exp (-t) * w' / (1 + v * (exp (-t) * w'))) *
        u ((1 + v * (exp (-t) * w')) * v + (1 + v * (exp (-t) * w')) ^ 2 * (exp t * v')) *
        l (t + t' + 2 * log (1 + v * (exp (-t) * w'))) := by
  have hs : exp (2 * log (1 + v * (exp (-t) * w'))) = (1 + v * (exp (-t) * w')) ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hz, sq]
  have he := h.exchange hz
  generalize hZ : 1 + v * (exp (-t) * w') = Z at hs he ⊢
  calc
    _ = k w * u v * (l t * k w') * u v' * l t' := by simp only [mul_assoc]
    _ = k w * (u v * k (exp (-t) * w')) * (l t * u v') * l t' := by
      rw [h.down]
      simp only [mul_assoc]
    _ = k w * k (exp (-t) * w' / Z) * u (Z * v) * (l (2 * log Z) * u (exp t * v')) * l t * l t' := by
      rw [he, h.up]
      simp only [mul_assoc]
    _ = _ := by
      rw [h.up, hs, k.add, u.add, show t + t' + 2 * log Z = 2 * log Z + t + t' by ring, l.add,
        l.add]
      simp only [mul_assoc]

/-- A symmetry fixing the edge group and reversing its two shifts. -/
structure Reverses (k m s : Flow G) (f : G →* G) : Prop where
  edge : ∀ t, f (m t) = m t
  left : ∀ a, f (k a) = k (-a)
  right : ∀ a, f (s a) = s (-a)

variable {f : G →* G} (hf : Reverses k m s f)
include hf

theorem flip_dilation (t : ℝ) : f (l t) = k (2 * (1 - exp (-t))) * l t := by
  have he : l t = (k (1 - exp (-t)))⁻¹ * m t := by rw [h.left, inv_mul_cancel_left]
  rw [he, map_mul, map_inv, hf.left, hf.edge, h.left, k.neg, inv_inv, inv_mul_cancel_left,
    ← mul_assoc, ← k.add, two_mul]

theorem flip_near (t : ℝ) :
    f (u 1 * l (-t) * u (-1)) = m t * (u 1 * l t * u (-1)) * m t := by
  have hs : s (1 - exp (-t)) = (m t)⁻¹ * (u 1 * l (-t) * u (-1)) := by
    rw [h.right, inv_mul_cancel_left]
  rw [h.right, map_mul, hf.edge, hf.right, s.neg, hs]
  simp only [mul_inv_rev, inv_inv, ← l.neg, ← u.neg, neg_neg, mul_assoc]

/-- The image of the translation in triangular coordinates. -/
theorem flip_translation {v : ℝ} (hv : 0 < 1 + 2 * v) :
    f (u v) = k (4 * v / (1 + 2 * v)) * u (-v * (1 + 2 * v)) * l (2 * log (1 + 2 * v)) := by
  have hp : 0 < 1 + v := by linarith
  have hb := Real.exp_log hp
  have hn : exp (-log (1 + v)) = (1 + v)⁻¹ := by rw [Real.exp_neg, hb]
  have hu : u v = l (log (1 + v)) * (u 1 * l (-log (1 + v)) * u (-1)) := by
    rw [h.near, neg_neg, hb, add_sub_cancel_left, ← mul_assoc, ← l.add, add_neg_cancel, l.zero,
      one_mul]
  have h₁ : m (log (1 + v)) = k (v / (1 + v)) * u 0 * l (log (1 + v)) := by
    rw [h.left, hn, u.zero, mul_one]
    congr 2
    field_simp
    ring
  have h₂ : u 1 * l (log (1 + v)) * u (-1) = k 0 * u (-v) * l (log (1 + v)) := by
    rw [h.near, h.up, hn, hb, k.zero, one_mul]
    congr 2
    field_simp
    ring
  have h₃ : f (l (log (1 + v))) = k (2 * v / (1 + v)) * u 0 * l (log (1 + v)) := by
    rw [h.flip_dilation hf, hn, u.zero, mul_one]
    congr 2
    field_simp
    ring
  have hb₂ : exp (-(log (1 + v) + log (1 + v))) = ((1 + v) * (1 + v))⁻¹ := by
    rw [Real.exp_neg, Real.exp_add, hb]
  have p₁ : k (v / (1 + v)) * u 0 * l (log (1 + v)) * (k 0 * u (-v) * l (log (1 + v))) =
      k (v / (1 + v)) * u (-v * (1 + v)) * l (log (1 + v) + log (1 + v)) := by
    rw [h.mul_cell (by norm_num), hb]
    simp only [mul_zero, add_zero, zero_div, one_pow, one_mul, Real.log_one, zero_add]
    rw [mul_comm (1 + v)]
  have hz : 1 + -v * (1 + v) * (((1 + v) * (1 + v))⁻¹ * (v / (1 + v))) =
      (1 + 2 * v) / ((1 + v) * (1 + v)) := by
    field_simp
    ring
  have p₂ := h.mul_cell (w := v / (1 + v)) (v := -v * (1 + v)) (t := log (1 + v) + log (1 + v))
    (w' := v / (1 + v)) (v' := 0) (t' := log (1 + v)) (by rw [hb₂, hz]; positivity)
  rw [hb₂, hz] at p₂
  have p₃ := h.mul_cell (w := 2 * v / (1 + v)) (v := 0) (t := log (1 + v))
    (w' := v / (1 + v) + ((1 + v) * (1 + v))⁻¹ * (v / (1 + v)) /
      ((1 + 2 * v) / ((1 + v) * (1 + v))))
    (v' := (1 + 2 * v) / ((1 + v) * (1 + v)) * (-v * (1 + v)) +
      ((1 + 2 * v) / ((1 + v) * (1 + v))) ^ 2 * (exp (log (1 + v) + log (1 + v)) * 0))
    (t' := log (1 + v) + log (1 + v) + log (1 + v) +
      2 * log ((1 + 2 * v) / ((1 + v) * (1 + v)))) (by norm_num)
  rw [hu, map_mul, h.flip_near hf, h₁, h₂, h₃, p₁, p₂, p₃, hn, hb, Real.log_div hv.ne' (by positivity),
    Real.log_mul hp.ne' hp.ne']
  refine cell ?_ ?_ ?_
  · field_simp
    ring
  · field_simp
    ring
  · rw [zero_mul, add_zero, Real.log_one]
    ring

omit hf in
private theorem centre (t : ℝ) :
    (u (-1) * l (log 2))⁻¹ * l t * (u (-1) * l (log 2)) = l t * u ((exp (-t) - 1) / 2) := by
  have h₂ : exp (-log 2) = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  calc
    _ = l (-log 2) * (u 1 * l t * u (-1)) * l (log 2) := by
      rw [mul_inv_rev, ← l.neg, ← u.neg, neg_neg]
      simp only [mul_assoc]
    _ = l t * (l (-log 2) * u (exp (-t) - 1)) * l (log 2) := by
      rw [h.near, ← mul_assoc, ← l.add, add_comm, l.add]
      simp only [mul_assoc]
    _ = _ := by
      rw [h.up, h₂, mul_assoc, mul_assoc, ← l.add, neg_add_cancel, l.zero, mul_one,
        one_div_mul_eq_div]

/-- In the symmetric coordinate the conjugation inverts the dilation. -/
theorem symmetric_dilation (t : ℝ) :
    u (-1) * l (log 2) * f ((u (-1) * l (log 2))⁻¹ * l t * (u (-1) * l (log 2))) *
      (u (-1) * l (log 2))⁻¹ = l (-t) := by
  have he : 0 < 1 + 2 * ((exp (-t) - 1) / 2) := by
    have := Real.exp_pos (-t)
    linarith
  have hZ : 1 + 2 * ((exp (-t) - 1) / 2) = exp (-t) := by ring
  have hs : f (l t * u ((exp (-t) - 1) / 2)) = l (-t) * u ((exp t - 1) / 2) := by
    have hp := Real.exp_pos t
    have hc := h.mul_cell (w := 2 * (1 - exp (-t))) (v := 0) (t := t)
      (w' := 4 * ((exp (-t) - 1) / 2) / exp (-t)) (v' := -((exp (-t) - 1) / 2) * exp (-t))
      (t' := 2 * -t) (by norm_num)
    rw [map_mul, h.flip_dilation hf, h.flip_translation hf he, hZ, Real.log_exp,
      ← mul_one (k (2 * _)), ← u.zero, hc, h.up, Real.exp_neg]
    simp only [mul_zero, zero_mul, add_zero, one_pow, one_mul, Real.log_one, zero_add, div_one]
    rw [show 2 * (1 - (exp t)⁻¹) + (exp t)⁻¹ * (4 * (((exp t)⁻¹ - 1) / 2) / (exp t)⁻¹) = 0 by
      field_simp
      ring, k.zero, one_mul]
    congr 2
    · field_simp
      ring
    · ring
  have hn := h.centre (-t)
  rw [neg_neg] at hn
  rw [h.centre, hs, ← hn]
  generalize u (-1) * l (log 2) = c
  group

private theorem near_translation {v : ℝ} (hv : 0 < 1 + v) :
    u (-1) * l (log 2) * f ((u (-1) * l (log 2))⁻¹ * u v * (u (-1) * l (log 2))) *
      (u (-1) * l (log 2))⁻¹ = k v := by
  have h₂ : exp (log 2) = 2 := Real.exp_log (by norm_num)
  have h₃ : exp (-log 2) = 1 / 2 := by rw [Real.exp_neg, h₂, one_div]
  have hc : (u (-1) * l (log 2))⁻¹ * u v * (u (-1) * l (log 2)) = u (v / 2) := by
    calc
      _ = l (-log 2) * (u 1 * u v * u (-1)) * l (log 2) := by
        rw [mul_inv_rev, ← l.neg, ← u.neg, neg_neg]
        simp only [mul_assoc]
      _ = _ := by
        rw [← u.add, ← u.add, add_neg_cancel_comm, h.up, h₃, mul_assoc, ← l.add, neg_add_cancel,
          l.zero, mul_one, one_div_mul_eq_div]
  have hz : 0 < 1 + 1 * v := by rwa [one_mul]
  have hk : (u (-1) * l (log 2))⁻¹ * k v * (u (-1) * l (log 2)) =
      k (4 * (v / 2) / (1 + 2 * (v / 2))) * u (-(v / 2) * (1 + 2 * (v / 2))) *
        l (2 * log (1 + 2 * (v / 2))) := by
    calc
      _ = l (-log 2) * (u 1 * k v * u (-1)) * l (log 2) := by
        rw [mul_inv_rev, ← l.neg, ← u.neg, neg_neg]
        simp only [mul_assoc]
      _ = l (-log 2) * k (v / (1 + v)) * u (1 + v) *
          (l (2 * log (1 + v)) * u (-1)) * l (log 2) := by
        rw [h.exchange hz]
        simp only [mul_assoc, one_mul, mul_one]
      _ = k (2 * (v / (1 + v))) * (l (-log 2) * u (1 + v + (1 + v) ^ 2 * -1)) *
          l (2 * log (1 + v)) * l (log 2) := by
        rw [h.down, h.up, neg_neg, h₂, two_mul (log (1 + v)), Real.exp_add, Real.exp_log hv, ← sq,
          u.add (1 + v) ((1 + v) ^ 2 * -1)]
        simp only [mul_assoc]
      _ = _ := by
        rw [h.up, h₃, ← mul_assoc, mul_assoc _ (l _) (l _), ← l.add, mul_assoc _ (l _) (l _),
          ← l.add, mul_div_cancel₀ v two_ne_zero]
        refine cell ?_ ?_ ?_ <;> ring
  rw [hc, h.flip_translation hf (by rwa [mul_div_cancel₀ v two_ne_zero]), ← hk]
  generalize u (-1) * l (log 2) = c
  group

/-- In the symmetric coordinate the conjugation exchanges the translations. -/
theorem symmetric_translation (v : ℝ) :
    u (-1) * l (log 2) * f ((u (-1) * l (log 2))⁻¹ * u v * (u (-1) * l (log 2))) *
      (u (-1) * l (log 2))⁻¹ = k v := by
  have hp : 0 < |v| + 1 := by positivity
  have he := Real.exp_log hp
  have hv : 0 < 1 + (|v| + 1)⁻¹ * v := by
    rw [show 1 + (|v| + 1)⁻¹ * v = (|v| + 1 + v) / (|v| + 1) by field_simp]
    have := neg_abs_le v
    exact div_pos (by linarith) hp
  have hu : u v = l (log (|v| + 1)) * u ((|v| + 1)⁻¹ * v) * l (-log (|v| + 1)) := by
    rw [h.up, he, mul_inv_cancel_left₀ hp.ne', mul_assoc, ← l.add, add_neg_cancel, l.zero, mul_one]
  have h₁ := h.symmetric_dilation hf (log (|v| + 1))
  have h₂ := h.symmetric_dilation hf (-log (|v| + 1))
  have h₃ := h.near_translation hf hv
  have hk : k v = l (-log (|v| + 1)) * k ((|v| + 1)⁻¹ * v) * l (log (|v| + 1)) := by
    rw [h.down, neg_neg, he, mul_inv_cancel_left₀ hp.ne', mul_assoc, ← l.add, neg_add_cancel,
      l.zero, mul_one]
  rw [neg_neg] at h₂
  rw [hk]
  refine Eq.trans ?_ (congrArg₂ (· * ·) (congrArg₂ (· * ·) h₁ h₃) h₂)
  rw [hu]
  generalize u (-1) * l (log 2) = c
  rw [show c⁻¹ * (l (log (|v| + 1)) * u ((|v| + 1)⁻¹ * v) * l (-log (|v| + 1))) * c =
    c⁻¹ * l (log (|v| + 1)) * c * (c⁻¹ * u ((|v| + 1)⁻¹ * v) * c) *
      (c⁻¹ * l (-log (|v| + 1)) * c) by group, map_mul, map_mul]
  group

end Triangle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
