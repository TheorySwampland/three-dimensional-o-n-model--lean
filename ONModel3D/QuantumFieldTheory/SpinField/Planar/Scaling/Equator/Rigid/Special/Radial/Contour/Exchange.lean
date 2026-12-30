module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Contour.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Contraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The shifted plate evolves by the conjugate heat before the
intermediate translation is removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Contour

open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Thermal.Dose.Transport.Physical
open Real (log exp)
open Filter Set
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {a s t u b : ℝ}

variable (h : Heats J l p)
include h

theorem exchange (ha : 0 ≤ a) (hu : 0 ≤ u) (x : H) :
    J.push (p u) (p a x) = p (a/(1+a*u))
      (l (-log (1+a*u)) (l (-log (1+a*u)) (J.push (p (u/(1+a*u))) x))) := by
  let b := log (1+a*u)
  have hj (y : H) : J.act (l b y) = l (-b) (J.act y) := by rw [← h.flip,J.twice]
  have he : exp (-b) = (1+a*u)⁻¹ := by rw [Real.exp_neg,Real.exp_log (by positivity)]
  have hh : J.push (p u) (l (-b) x) = l (-b) (J.push (p (u/(1+a*u))) x) := by
    rw [h.down _ (by positivity),neg_neg,Real.exp_log (by positivity),
      show (1+a*u)*(u/(1+a*u))=u by field_simp]
  rw [J.push_apply,← show J.push (p a) (J.act x) = J.act (p a x) by rw [J.push_apply,J.twice],
    h.exchange _ _ hu ha, mul_comm u a]
  change J.act (l b (J.push (p a) (p u (l b (J.act x))))) = _
  rw [hj,J.push_apply,J.twice]
  rw [h.scale _ _ ha,he,mul_comm _ a,← div_eq_mul_inv]
  have hflip : l b (J.act x) = J.act (l (-b) x) := by rw [← h.flip b x,J.twice]
  rw [hflip]
  change p _ (l (-b) (J.push (p u) (l (-b) x))) = _
  rw [hh]

theorem exchange_cell {d : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hd : 0 < d) (hb : 0 ≤ b)
    (x : H) :
    J.push (p u) (p a (l (log d) (J.push (p b) x))) =
      p (a/(1+a*u)) (l (log (d/(1+a*u)^2)) (J.push (p (d*u/(1+a*u)+b)) x)) := by
  have hg : 0 < 1+a*u := by positivity
  have hmove (y : H) : J.push (p (u/(1+a*u))) (l (log d) y) =
      l (log d) (J.push (p (d*u/(1+a*u))) y) := by
    rw [h.down _ (by positivity), Real.exp_neg, Real.exp_log hd,
      show d⁻¹*(d*u/(1+a*u))=u/(1+a*u) by field_simp]
  rw [exchange h ha hu,hmove,h.push_add (by positivity) hb,Heats.dilate_add,
    Heats.dilate_add,Real.log_div hd.ne' (by positivity),Real.log_pow]
  push_cast
  rw [show -log (1+a*u)+ -log (1+a*u)+log d = log d - 2*log (1+a*u) by ring]

/-- Negative increments of the motion are positive conjugate heats. -/
theorem wave_shift (ha : 0 < a) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hst : s ≤ t) (x : H) :
    p (a/4) (wave J l p a x s) =
      J.push (p ((t-s)/a)) (p (a/4) (wave J l p a x t)) := by
  have h₁ : 0 < 2-t := by linarith [ht.2]
  have h₂ : 0 < 2-s := by linarith [hs.2]
  have hf : 0 < front a t := div_pos ha h₁
  have he : 1+front a t*((t-s)/a) = (2-s)/(2-t) := by
    rw [front]
    field_simp
    ring
  rw [uncut h ha hs,uncut h ha ht,
    exchange_cell h hf.le (div_nonneg (sub_nonneg.mpr hst) ha.le)
      (scale_pos ha ht) (last_pos ht).le,he]
  have e₁ : front a t / ((2-s)/(2-t)) = front a s := by
    unfold front
    field_simp
  have e₂ : scale a t / ((2-s)/(2-t))^2 = scale a s := by
    unfold scale
    field_simp
  have e₃ : scale a t * ((t-s)/a) / ((2-s)/(2-t)) + last t = last s := by
    unfold scale last
    field_simp
    ring
  rw [e₁,e₂,e₃]

/-- At a chosen time, the label may be read as an ordinary translated
preparation whenever its quarter modular coordinate is given. -/
theorem wave_read (ha : 0 < a) (ht : t ∈ Icc (0:ℝ) 1) {r : ℝ} (hr : 0 < r)
    (he : scale a t = 2*r*last t) {x y : H}
    (hy : p r y = l (log (2*r)) (J.push (p 1) (l (log (last t)) x))) :
    wave J l p a x t = p (front a t - a/4+r) y := by
  have hb := last_pos ht
  have h₁ : J.push (p 1) (l (log (last t)) x) =
      l (log (last t)) (J.push (p (last t)) x) := by
    rw [h.down _ hb.le,Real.exp_neg,Real.exp_log hb,inv_mul_cancel₀ hb.ne']
  rw [h.add _ _ (gap ha ht).le hr.le,hy,h₁,Heats.dilate_add,
    ← Real.log_mul (by positivity) hb.ne',wave,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Contour
end
