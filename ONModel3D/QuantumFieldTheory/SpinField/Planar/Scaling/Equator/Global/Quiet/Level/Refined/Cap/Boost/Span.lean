module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Probe
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A disk with normalized radius at most w/16 fits throughout the
signed boost, including one extra unit of rapidity at either end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost

open UniqueCFT.Geometry.Wedge (Point boost)
open UniqueCFT.Geometry.Pulse (position time)
open Rigid.Special.Axis.Dilation (core)
open Real (exp log)

variable {w r t σ : ℝ} {p : Point}

private theorem reach (hw : 0 < w) (h₁ : w ≤ 1) (hr : 0 < r) (hb : r ≤ w/16)
    (hs : |σ| = 1) (ht : t ≤ |σ*log w|+1) : exp t*r ≤ 3/16 := by
  rw [abs_mul,hs,one_mul,abs_of_nonpos (Real.log_nonpos hw.le h₁)] at ht
  calc
    _ ≤ exp (-log w+1)*(w/16) :=
      mul_le_mul (Real.exp_le_exp.mpr ht) hb hr.le (Real.exp_pos _).le
    _ = exp 1/16 := by rw [Real.exp_add,Real.exp_neg,Real.exp_log hw]; field_simp
    _ ≤ 3/16 := by linarith only [Real.exp_one_lt_three]

private theorem null (hp : p ∈ core r) : |p.1| < r ∧ |p.2.1| < r ∧ |p.2.2| < r := by
  change ‖position p‖ + |time p| < r at hp
  have hx := Complex.abs_re_le_norm (position p)
  have hy := Complex.abs_im_le_norm (position p)
  have he : p.1 = (position p).im - time p := by
    simp only [position,time]
    ring
  have hf : p.2.2 = (position p).im + time p := by
    simp only [position,time]
    ring
  refine ⟨?_,hx.trans_lt ((le_add_of_nonneg_right (abs_nonneg _)).trans_lt hp),?_⟩
  · rw [he]
    exact (abs_sub _ _).trans_lt ((add_le_add hy le_rfl).trans_lt hp)
  rw [hf]
  exact (abs_add_le _ _).trans_lt ((add_le_add hy le_rfl).trans_lt hp)

theorem span (hs : |σ| = 1) (hw : 0 < w) (h₁ : w ≤ 1) (hr : 0 < r) (hb : r ≤ w/16)
    (ht : |t| ≤ |σ*log w|+1) : boost (exp t) '' core r ⊆ core (1/2) := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨ha,hx,hv⟩ := null hp
  let q := boost (exp t) p
  have hq : |q.1| < 3/16 := by
    change |p.1 / exp t| < 3/16
    rw [abs_div,abs_of_pos (Real.exp_pos _),div_eq_inv_mul,← Real.exp_neg]
    exact (mul_lt_mul_of_pos_left ha (Real.exp_pos _)).trans_le
      (reach hw h₁ hr hb hs ((neg_le_abs t).trans ht))
  have hq' : |q.2.2| < 3/16 := by
    change |exp t * p.2.2| < 3/16
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_lt_mul_of_pos_left hv (Real.exp_pos _)).trans_le
      (reach hw h₁ hr hb hs ((le_abs_self t).trans ht))
  have hy : |(position q).im| < 3/16 := by
    change |(q.1+q.2.2)/2| < 3/16
    rw [abs_div,abs_of_pos (two_pos : (0:ℝ)<2)]
    linarith only [abs_add_le q.1 q.2.2,hq,hq']
  have hu : |time q| < 3/16 := by
    rw [time,abs_div,abs_of_pos (two_pos : (0:ℝ)<2)]
    linarith only [abs_sub q.2.2 q.1,hq,hq']
  change ‖position q‖ + |time q| < 1/2
  have hx' : |(position q).re| < r := hx
  linarith only [Complex.norm_le_abs_re_add_abs_im (position q),hx',hy,hu,hb,h₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost
end
