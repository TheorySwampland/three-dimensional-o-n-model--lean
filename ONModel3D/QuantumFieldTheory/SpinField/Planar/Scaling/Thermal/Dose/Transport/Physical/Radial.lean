module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Semigroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The radial contraction around the unit disk as an explicit product of
conjugate heat, a dilation and heat. It is a symmetric semigroup and
propagates every vector read on a plane outside the disk. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Filter Set
open Real (exp log)
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {J : Conjugation E}
    {l : Flow (Motion E)} {p : ℝ → E →L[ℂ] E}

/-- The contraction by the factor r in the radial coordinate. -/
noncomputable def radial (J : Conjugation E) (l : Flow (Motion E)) (p : ℝ → E →L[ℂ] E) (r : ℝ) :
    E →L[ℂ] E :=
  (J.push (p ((1 - r) / (1 + r)))).comp
    ((l (log ((1 + r) ^ 2 / (4 * r)))).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (p ((1 - r) / (1 + r))))

theorem radial_apply (r : ℝ) (x : E) : radial J l p r x =
    J.push (p ((1 - r) / (1 + r))) (l (log ((1 + r) ^ 2 / (4 * r)))
      (p ((1 - r) / (1 + r)) x)) := rfl

namespace Heats

variable (h : Heats J l p)
include h

omit h in
theorem dilate_add (s t : ℝ) (x : E) : l s (l t x) = l (s + t) x := by rw [l.add]; rfl

theorem down (t : ℝ) {b : ℝ} (hb : 0 ≤ b) (x : E) :
    l t (J.push (p b) x) = J.push (p (exp (-t) * b)) (l t x) := by
  have hj (s : ℝ) (y : E) : J.act (l s y) = l (-s) (J.act y) := by
    rw [← h.flip, J.twice]
  have ht (y : E) : l t (J.act y) = J.act (l (-t) y) := by rw [hj, neg_neg]
  rw [J.push_apply, J.push_apply, ht, h.scale _ _ hb, hj]

theorem back (t : ℝ) {a : ℝ} (ha : 0 ≤ a) (x : E) :
    p a (l t x) = l t (p (exp (-t) * a) x) := by
  rw [h.scale _ _ (by positivity), ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    one_mul]

theorem push_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : E) :
    J.push (p a) (J.push (p b) x) = J.push (p (a + b)) x := by
  rw [J.push_apply, J.push_apply, J.push_apply, J.twice, ← h.add a b ha hb]

/-- The product of two operators in triangular form. -/
theorem mul_cell {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (t t' : ℝ) (x : E) :
    J.push (p b) (l t (p a (J.push (p b') (l t' (p a' x))))) =
      J.push (p (b + exp (-(t + log (1 + a * b'))) * b'))
        (l (t + t' + 2 * log (1 + a * b')) (p (exp (-(log (1 + a * b') + t')) * a + a') x)) := by
  rw [h.exchange a b' ha hb', dilate_add, dilate_add, h.down _ hb', h.back _ ha,
    dilate_add, h.push_add hb (by positivity), ← h.add _ _ (by positivity) ha']
  congr 3
  ring

theorem radial_mul {r s : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) (hs : s ∈ Ioc (0:ℝ) 1) (x : E) :
    radial J l p r (radial J l p s x) = radial J l p (r * s) x := by
  have hr₀ := hr.1
  have hs₀ := hs.1
  have h₁ : 0 ≤ (1 - r) / (1 + r) := div_nonneg (by linarith [hr.2]) (by linarith)
  have h₂ : 0 ≤ (1 - s) / (1 + s) := div_nonneg (by linarith [hs.2]) (by linarith)
  have hz : 1 + (1 - r) / (1 + r) * ((1 - s) / (1 + s)) =
      2 * (1 + r * s) / ((1 + r) * (1 + s)) := by
    field_simp
    ring
  have hp : 0 < 2 * (1 + r * s) / ((1 + r) * (1 + s)) := by positivity
  rw [radial_apply, radial_apply, h.mul_cell h₁ h₁ h₂ h₂, hz, radial_apply]
  have e₁ : exp (-(log ((1 + r) ^ 2 / (4 * r)) + log (2 * (1 + r * s) / ((1 + r) * (1 + s))))) =
      ((1 + r) ^ 2 / (4 * r) * (2 * (1 + r * s) / ((1 + r) * (1 + s))))⁻¹ := by
    rw [Real.exp_neg, Real.exp_add, Real.exp_log (by positivity), Real.exp_log hp]
  have e₂ : exp (-(log (2 * (1 + r * s) / ((1 + r) * (1 + s))) + log ((1 + s) ^ 2 / (4 * s)))) =
      ((2 * (1 + r * s) / ((1 + r) * (1 + s))) * ((1 + s) ^ 2 / (4 * s)))⁻¹ := by
    rw [Real.exp_neg, Real.exp_add, Real.exp_log hp, Real.exp_log (by positivity)]
  have e₃ : log ((1 + r) ^ 2 / (4 * r)) + log ((1 + s) ^ 2 / (4 * s)) +
      2 * log (2 * (1 + r * s) / ((1 + r) * (1 + s))) =
        log ((1 + r * s) ^ 2 / (4 * (r * s))) := by
    rw [two_mul, ← Real.log_mul hp.ne' hp.ne', ← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  rw [e₁, e₂, e₃]
  congr 3
  · field_simp
    ring
  · congr 2
    field_simp
    ring

/-- Heat moves a read vector by the radial contraction. -/
theorem propagate {r t : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) (ht : 0 < t) (x : E) :
    p (t * (1 - r)) (l (log (2 * (r * t))) (J.push (p 1) x)) =
      l (log (2 * t)) (J.push (p 1) (radial J l p r x)) := by
  have hr₀ := hr.1
  have hn : 0 ≤ 1 - r := by linarith [hr.2]
  have h₁ : 0 ≤ (1 - r) / (1 + r) := div_nonneg hn (by linarith)
  have h₂ : 0 ≤ (1 - r) / (2 * r) := div_nonneg hn (by linarith)
  have hz : 1 + (1 - r) / (2 * r) * 1 = (1 + r) / (2 * r) := by
    field_simp
    ring
  have hq : 0 < (1 + r) / (2 * r) := by positivity
  have e₁ : exp (-log (2 * (r * t))) * (t * (1 - r)) = (1 - r) / (2 * r) := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  have e₂ : exp (-log ((1 + r) / (2 * r))) * ((1 - r) / (2 * r)) = (1 - r) / (1 + r) := by
    rw [Real.exp_neg, Real.exp_log hq]
    field_simp
  have e₃ : log (2 * (r * t)) + log ((1 + r) / (2 * r)) =
      log (2 * t) + (log r + log ((1 + r) / (2 * r))) := by
    rw [← mul_assoc, mul_right_comm, Real.log_mul (by positivity) hr₀.ne']
    ring
  have e₄ : exp (-(log r + log ((1 + r) / (2 * r)))) * 1 = 1 + (1 - r) / (1 + r) := by
    rw [Real.exp_neg, Real.exp_add, Real.exp_log hr₀, Real.exp_log hq]
    field_simp
    ring
  have e₅ : log r + log ((1 + r) / (2 * r)) + log ((1 + r) / (2 * r)) =
      log ((1 + r) ^ 2 / (4 * r)) := by
    rw [← Real.log_mul hr₀.ne' hq.ne', ← Real.log_mul (by positivity) hq.ne']
    congr 1
    field_simp
    ring
  rw [h.back _ (mul_nonneg ht.le hn), e₁, h.exchange _ _ h₂ zero_le_one, hz, h.back _ h₂, e₂,
    dilate_add, e₃, ← dilate_add, h.down _ zero_le_one, e₄, dilate_add, e₅, radial_apply,
    h.push_add zero_le_one h₁]

/-- One doubling of the distance. -/
theorem double {t : ℝ} (ht : 0 < t) (x : E) :
    p t (l (log (2 * t)) (J.push (p 1) x)) =
      l (log (2 * (2 * t))) (J.push (p 1) (radial J l p (1 / 2) x)) := by
  have he := h.propagate (r := 1 / 2) (t := 2 * t) (by norm_num) (by positivity) x
  rwa [show 2 * t * (1 - 1 / 2) = t by ring, show 2 * (1 / 2 * (2 * t)) = 2 * t by ring] at he

end Heats

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
