module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Exchange
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The modular motion of a centred interval as two equal time
translations and one opposite translation. The dilation disappears
exactly, so no domain of a dilation generator is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Arc

open UniqueCFT.Geometry.Wedge
open Thermal.Dose.Transport.Physical (Triangle)
open Real (exp log)
open scoped Topology Real

def step (t : ℝ) := (exp (t/2) - 1)/(exp (t/2)+1)
def bend (t : ℝ) := (exp (t/2) - exp (-(t/2)))/2

theorem step_zero : step 0 = 0 := by simp [step]
theorem turn_zero : bend 0 = 0 := by simp [bend]

theorem step_deriv : HasDerivAt step (1/4) 0 := by
  have he := ((hasDerivAt_id' (0:ℝ)).div_const 2).exp
  have hd := (he.sub_const 1).div (he.add_const 1) (by positivity)
  norm_num [step] at hd ⊢
  exact hd

theorem turn_deriv : HasDerivAt bend (1/2) 0 := by
  have he := (hasDerivAt_id' (0:ℝ)).div_const 2
  have hd := (he.exp.sub he.neg.exp).div_const 2
  norm_num [bend] at hd ⊢
  exact hd

variable {G : Type*} [Group G] {l u k m s : Flow G} (h : Triangle l u k m s)

private def gap (t : ℝ) := (1 - exp (-t))/2

include h

private theorem exchange (t : ℝ) :
    u (-(1+step t)) * k (gap t) = k (bend t) * u (step t-1) * l (-t) := by
  have he : exp (-t) = (exp (t/2))⁻¹ * (exp (t/2))⁻¹ := by
    rw [← Real.exp_neg,← Real.exp_add,show -(t/2) + -(t/2) = -t by ring]
  have hs : 1 + -(1+step t) * gap t = exp (-(t/2)) := by
    rw [step,gap,he,Real.exp_neg]
    field_simp [(Real.exp_pos (t/2)).ne']
    ring
  have hp : 0 < 1 + -(1+step t) * gap t := hs.symm ▸ Real.exp_pos (-(t/2))
  have hm := h.exchange hp
  rw [hs,Real.log_exp,show 2 * -(t/2) = -t by ring] at hm
  refine hm.trans ?_
  have h₁ : gap t / exp (-(t/2)) = bend t := by
    rw [gap,he,bend,Real.exp_neg]
    field_simp [(Real.exp_pos (t/2)).ne']
  have h₂ : exp (-(t/2)) * -(1+step t) = step t-1 := by
    rw [Real.exp_neg,step]
    field_simp [(Real.exp_pos (t/2)).ne']
    ring
  rw [h₁,h₂]

theorem centred (t : ℝ) :
    (u (-1) * l (log 2)) * m t * (u (-1) * l (log 2))⁻¹ =
      u (step t) * k (bend t) * u (step t) := by
  have hp : u (-1) = u (step t) * u (-(1+step t)) := by rw [← u.add]; congr 1; ring
  have hk : l (log 2) * k (1-exp (-t)) = k (gap t) * l (log 2) := by
    rw [h.down,Real.exp_neg,Real.exp_log two_pos,inv_mul_eq_div,gap]
  have hl : l (log 2) * l t * (l (log 2))⁻¹ = l t := by
    rw [← l.add,add_comm,l.add,mul_assoc,mul_inv_cancel,mul_one]
  calc
    _ = u (-1) * (l (log 2) * k (1-exp (-t))) * l t * (l (log 2))⁻¹ * u 1 := by
      rw [h.left,mul_inv_rev,← u.neg,neg_neg]
      simp only [mul_assoc]
    _ = u (step t) * (u (-(1+step t)) * k (gap t)) * l t * u 1 := by
      rw [hk,hp]
      have he : l (log 2) * (l t * (l (log 2))⁻¹) = l t := by rw [← mul_assoc,hl]
      simp only [mul_assoc,he]
    _ = _ := by
      rw [exchange h]
      have hq : l (-t) * (l t * u 1) = u 1 := by
        rw [← mul_assoc,← l.add,neg_add_cancel,l.zero,one_mul]
      simp only [mul_assoc,hq,← u.add,sub_add_cancel]

theorem dilated (t : ℝ) {b : ℝ} (hb : 0 < b) :
    l (log b) * (u (step t) * k (bend t) * u (step t)) * (l (log b))⁻¹ =
      u (b * step t) * k (bend t / b) * u (b * step t) := by
  rw [← mul_assoc,← mul_assoc,h.up,mul_assoc _ (l (log b)),h.down,
    ← mul_assoc _ (k _),mul_assoc _ (l (log b)),h.up,Real.exp_neg,Real.exp_log hb,inv_mul_eq_div]
  simp only [mul_assoc,mul_inv_cancel,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Arc
