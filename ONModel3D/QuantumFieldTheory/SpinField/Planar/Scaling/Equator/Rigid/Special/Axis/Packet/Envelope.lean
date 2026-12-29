module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Tail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Uniform integrable envelopes on closed regions away from zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet

open MeasureTheory Complex Set Spectral
open scoped ContDiff

variable {g : ℝ → ℝ} {q r x : ℝ} {z : ℂ}

def tangent (g : ℝ → ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  I * value (fun y => y*g y) (z*x) * x

theorem tangent_deriv (hg : Continuous g) (hc : HasCompactSupport g) (z : ℂ) (x : ℝ) :
    HasDerivAt (fun u : ℂ => value g (u*x)) (tangent g z x) z := by
  simpa only [tangent,one_mul] using!
    (deriv hg hc (z*x)).comp z ((hasDerivAt_id' z).mul_const (x:ℂ))

theorem tangent_continuous (hg : Continuous g) (hc : HasCompactSupport g) (z : ℂ) :
    Continuous (tangent g z) :=
  (continuous_const.mul ((continuous (continuous_id.mul hg) hc.mul_left).comp
    (continuous_const.mul continuous_ofReal))).mul continuous_ofReal

private theorem bound {B : ℝ} (hB : 0 ≤ B)
    (k : ℕ) (hr : 0 < r) (hr' : r ≤ 1)
    (hz : r ≤ ‖z‖) (hx : 0 < x) :
    B / (1+‖z*(x:ℂ)‖)^(k+1) * (1+x) ≤ (B / r^(k+1)) * tail k x := by
  rw [norm_mul,norm_real,Real.norm_of_nonneg hx.le]
  have hl : r*(1+x) ≤ 1+‖z‖*x := by
    rw [mul_add,mul_one]
    exact add_le_add hr' (mul_le_mul_of_nonneg_right hz hx.le)
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hB (by positivity)
    (pow_le_pow_left₀ (by positivity) hl (k+1))) (by positivity : 0 ≤ 1+x)).trans_eq ?_
  rw [mul_pow,pow_succ (1+x),tail]
  field_simp

theorem envelope (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hp : tsupport g ⊆ Ioi 0) (hr : 0 < r) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 ≤ z.im → r ≤ ‖z‖ → ∀ x : ℝ, 0 < x →
      ‖value g (z*x)‖ ≤ C * tail k x ∧ ‖tangent g z x‖ ≤ C * tail k x := by
  obtain ⟨B,hB,h⟩ := decay hg hc hp (k+1)
  obtain ⟨D,hD,d⟩ := decay (contDiff_id.mul hg) hc.mul_left
    (tsupport_mul_subset_right.trans hp) (k+1)
  refine ⟨(B+D)/(min r 1)^(k+1),by positivity,fun z hi hz x hx => ?_⟩
  have hi' : 0 ≤ (z*x).im := by simpa using mul_nonneg hi hx.le
  have hb := bound (add_nonneg hB.le hD.le) k (lt_min hr one_pos) (min_le_right _ _)
    ((min_le_left _ _).trans hz) hx
  constructor
  · refine le_trans ?_ hb
    exact (le_mul_of_one_le_right (norm_nonneg _) (show 1 ≤ 1+x by linarith only [hx])).trans
      (mul_le_mul_of_nonneg_right ((h _ hi').trans (div_le_div_of_nonneg_right
        (le_add_of_nonneg_right hD.le) (by positivity))) (by positivity))
  rw [tangent,norm_mul,norm_real,Real.norm_of_nonneg hx.le,norm_mul,norm_I,one_mul]
  refine le_trans ?_ hb
  exact mul_le_mul ((d _ hi').trans (div_le_div_of_nonneg_right
    (le_add_of_nonneg_left hB.le) (by positivity))) (le_add_of_nonneg_left zero_le_one)
    hx.le (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet
end
