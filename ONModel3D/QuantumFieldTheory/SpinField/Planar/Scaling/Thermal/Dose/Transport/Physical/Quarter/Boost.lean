module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Exchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The modular motion of the symmetric interval as a product of a translation,
a dilation and a translation about the opposite point. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Geometry.Wedge (Flow)
open Real (log exp)

namespace Triangle

variable {G : Type*} [Group G] {l u k m s : Flow G} (h : Triangle l u k m s)
include h

theorem symmetric_boost {r : ℝ} (hr : r ∈ Set.Ioo (-1:ℝ) 1) :
    (u (-1) * l (log 2)) * m (log ((1+r)/(1-r))) * (u (-1) * l (log 2))⁻¹ =
      k r * l (-log (1-r^2)) * u r := by
  have hp : 0 < 1+r := by linarith [hr.1]
  have hn : 0 < 1-r := by linarith [hr.2]
  have hz : 0 < 1-r^2 := by nlinarith [mul_pos hp hn]
  let t := log ((1+r)/(1-r))
  let a := r/(1+r)
  let b := (1+r)⁻¹
  have hb : 0 < b := inv_pos.mpr hp
  have ht : exp t = (1+r)/(1-r) := Real.exp_log (div_pos hp hn)
  have hk : l (log 2) * k (1-exp (-t)) = k a * l (log 2) := by
    rw [h.down,Real.exp_neg,Real.exp_log two_pos,Real.exp_neg,ht]
    congr 2
    unfold a
    field_simp
    ring
  have htr : (u (-1) * l (log 2)) * m t * (u (-1) * l (log 2))⁻¹ =
      u (-1) * k a * l t * u 1 := by
    rw [mul_inv_rev,← u.neg,neg_neg,h.left,← mul_assoc, mul_assoc (u (-1)),← mul_assoc (l (log 2)) (k _),hk]
    have hc : l (log 2) * l t = l t * l (log 2) := by rw [← l.add,← l.add,add_comm]
    simp only [mul_assoc]
    rw [← mul_assoc (l _),hc,mul_assoc,← mul_assoc (l (log 2)),mul_inv_cancel,one_mul]
  have hd : 1 + -1 * a = b := by unfold a b; field_simp; ring
  have hc := h.exchange (v := -1) (w := a) (by rwa [hd])
  rw [hd,show a / b = r by unfold a b; field_simp,mul_neg_one] at hc
  have hq : 2*log b + t = -log (1-r^2) := by
    unfold t b
    rw [Real.log_inv,Real.log_div hp.ne' hn.ne',
      show 1-r^2 = (1+r)*(1-r) by ring, Real.log_mul hp.ne' hn.ne']
    ring
  have hx : exp (-log (1-r^2)) = (1-r^2)⁻¹ := by rw [Real.exp_neg,Real.exp_log hz]
  have hi : -b + (1-r^2)⁻¹ * 1 = (1-r^2)⁻¹ * r := by unfold b; field_simp; ring
  rw [htr,hc,mul_assoc _ (l (2*log b)) (l t),← l.add,hq]
  simp only [mul_assoc]
  rw [h.up,h.up,hx,← mul_assoc (u _),← u.add,hi]

end Triangle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
