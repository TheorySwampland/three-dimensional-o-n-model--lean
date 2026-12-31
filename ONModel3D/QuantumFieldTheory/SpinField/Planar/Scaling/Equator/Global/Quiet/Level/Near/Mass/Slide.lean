module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Mass.Shell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform translation estimate for the clipped radial kernel.
It uses the integrability of the inverse square in dimension three,
without excluding a shrinking neighborhood of the pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Mass

open Critical Critical.Interaction Filter Real Set MeasureTheory
open Split (inside face flux)
open QFTInfra.Foundation (Point)
open Seam (Uniform Modulus)
open Mean (profile)
open scoped Topology

variable {a b d K T s ε κ c r t B E E₁ E₂ p : ℝ} {f : ℝ → ℝ} {x y : Point 2}

theorem reciprocal (hr : 0 < r) (ht : 0 < t) :
    1/(r*t) ≤ 1/r^2+1/t^2 := by
  field_simp
  nlinarith only [sq_nonneg (r-t),mul_pos hr ht]

theorem numerator (hK : 0 < K) (hs : 0 < s) (hs' : s ≤ 1) (hf : Modulus K s f)
    (hr : 0 < r) (ht : t ∈ Ioc (0:ℝ) 4) :
    |f r*t-f t*r| ≤ 9*K/s*|r-t| := by
  rw [show f r*t-f t*r = (f r-f t)*t-f t*(r-t) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos ht.1]
  have h₁ := mul_le_mul (hf.diff _ hr.le _ ht.1.le) ht.2 ht.1.le (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (hf.size _ ht.1.le) (abs_nonneg (r-t))
  refine (add_le_add h₁ h₂).trans ?_
  have he : K ≤ K/s := le_div_iff₀ hs |>.mpr (mul_le_of_le_one_right hK.le hs')
  exact (add_le_add (le_refl (2*K/s*|r-t| * 4))
    (mul_le_mul_of_nonneg_right he (abs_nonneg (r-t)))).trans_eq (by ring)

theorem radial_slide (hK : 0 < K) (hs : 0 < s) (hs' : s ≤ 1) (hT : 0 < T)
    (hf : Modulus K s (face d f)) (hr : 0 < r) (ht : 0 < t)
    (he : |r-t| ≤ 2*ε) (hε : ε ≤ 1) :
    |T*face d f r/r-T*face d f t/t| ≤
      T*(9*K/s*(2*ε))*(shell 0 4 r + shell 0 4 t) := by
  have hε' : 0 ≤ ε := by linarith only [(abs_nonneg _).trans he]
  by_cases h : 2 ≤ r ∧ 2 ≤ t
  · rw [face,face,ite_eq_right h.1.not_gt,ite_eq_right h.2.not_gt]
    simp only [mul_zero,zero_div,sub_self,abs_zero]
    exact mul_nonneg (by positivity) (add_nonneg (shell_nonneg _ _ _) (shell_nonneg _ _ _))
  have hb : r ≤ 4 ∧ t ≤ 4 := by
    have h₁ := abs_le.mp he
    rw [not_and_or] at h
    rcases h with h|h <;> constructor <;> linarith only [h₁.1,h₁.2,hε,h]
  have hr' : r ∈ Ioc (0:ℝ) 4 := ⟨hr,hb.1⟩
  have ht' : t ∈ Ioc (0:ℝ) 4 := ⟨ht,hb.2⟩
  rw [shell,indicator_of_mem hr',indicator_of_mem ht',
    show T*face d f r/r-T*face d f t/t =
      T*(face d f r*t-face d f t*r)*(1/(r*t)) by field_simp,
    abs_mul,abs_mul,abs_of_pos hT,abs_of_pos (by positivity : 0 < 1/(r*t))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    ((numerator hK hs hs' hf hr ht').trans (mul_le_mul_of_nonneg_left he (by positivity))) hT.le)
    (reciprocal hr ht) (by positivity) (by positivity)

def slip (K T s ε : ℝ) := T*(9*K/s*(2*ε))*(32*π)

theorem slide (hK : 0 < K) (hs : 0 < s) (hs' : s ≤ 1) (hT : 0 < T)
    (hf : Modulus K s (face d f)) (hi : Integrable (inside d T f))
    (hx : ‖x‖ ≤ ε) (hε : ε ≤ 1) :
    (∫ y, |inside d T f (y-x)-inside d T f y|) ≤ slip K T s ε := by
  have hi' : Integrable (fun y => inside d T f (y-x)) :=
    (measurePreserving_sub_right volume x).integrable_comp_of_integrable hi
  have hw := integrable (a := 0) le_rfl 4
  have hw' : Integrable (fun y => weight 0 4 (y-x)) :=
    (measurePreserving_sub_right volume x).integrable_comp_of_integrable hw
  refine (integral_mono_ae (hi'.sub hi).abs
    ((hw'.add hw).const_mul (T*(9*K/s*(2*ε)))) ?_).trans_eq ?_
  · have hn (z : Point 2) : ∀ᵐ y, y ≠ z := by simp [ae_iff]
    filter_upwards [hn 0,hn x] with y hy hy'
    refine radial_slide hK hs hs' hT hf (Collision.radius_pos (sub_ne_zero.mpr hy'))
      (Collision.radius_pos hy) ?_ hε
    rw [abs_sub_comm]
    have hb := Screen.radius_diff (y-x) y
    rw [sub_sub_cancel] at hb
    exact hb.trans ((Collision.Ring.radius_le_two_norm x).trans
      (mul_le_mul_of_nonneg_left hx zero_le_two))
  rw [integral_const_mul,Pi.add_def,integral_add hw' hw,integral_sub_right_eq_self,
    mass le_rfl (by norm_num : (0:ℝ) ≤ 4),slip]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Mass
end
