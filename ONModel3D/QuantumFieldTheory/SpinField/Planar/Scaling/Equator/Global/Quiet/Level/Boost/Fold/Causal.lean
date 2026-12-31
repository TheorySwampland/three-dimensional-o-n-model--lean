module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Shadow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! For rapidities of the same sign no shadow grows beyond the shadow at the total rapidity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

open UniqueCFT.Geometry.Pulse (time position mem_shadow spacelike_dist)

private theorem ordered (hr : 1 ≤ r) (hx : 0 ≤ x.im) :
    x.im/r ≤ r*x.im :=
  (div_le_self hx hr).trans (le_mul_of_one_le_left hx hr)

private theorem nested (hs : 1 ≤ s) (hr : 1 ≤ r) (hx : 0 ≤ x.im)
    (hy : y ∈ shadow (boost r (plane x))) (hz : z ∈ shadow (boost s (plane y))) :
    z ∈ shadow (boost (s*r) (plane x)) := by
  have hs' := zero_lt_one.trans_le hs
  have hr' := zero_lt_one.trans_le hr
  let p := boost r (plane x)
  let q := boost s (plane y)
  let t := boost s p
  have hu : p.1 ≤ y.im ∧ y.im ≤ p.2.2 := by
    rcases between hy with h|h
    · exact h
    have he : p.1 ≤ p.2.2 := ordered hr hx
    exact ⟨he.trans h.1,h.2.trans he⟩
  have hy' : 0 ≤ y.im := (div_nonneg hx hr'.le).trans hu.1
  have hq : 0 ≤ time q := div_nonneg (sub_nonneg.mpr (ordered hs hy')) zero_le_two
  have ht : time q ≤ time t := by
    exact div_le_div_of_nonneg_right (sub_le_sub (mul_le_mul_of_nonneg_left hu.2 hs'.le)
      (div_le_div_of_nonneg_right hu.1 hs'.le)) (by norm_num : (0:ℝ) ≤ 2)
  have hc : ¬spacelike t q := by
    change ¬ 0 < (p.1/s-y.im/s)*(s*p.2.2-s*y.im)+(p.2.1-y.re)^2
    rw [← sub_div,← mul_sub,div_mul_eq_mul_div,mul_left_comm,mul_div_cancel_left₀ _ hs'.ne']
    exact not_lt.mpr (shadow_ineq hy)
  rw [spacelike_dist,not_lt,abs_of_nonneg (sub_nonneg.mpr ht)] at hc
  rw [← boost_mul]
  change dist z (position t) ≤ |time t|
  change dist z (position q) ≤ |time q| at hz
  rw [abs_of_nonneg hq] at hz
  rw [abs_of_nonneg (hq.trans ht),dist_comm]
  exact (dist_triangle _ (position q) _).trans (by
    rw [dist_comm (position q) z]
    linarith only [hc,hz])

private theorem mirror (r : ℝ) (x y : ℂ) :
    -y ∈ shadow (boost r (plane (-x))) ↔ y ∈ shadow (boost r (plane x)) := by
  simp only [mem_shadow,boost,plane,spacelike,Complex.neg_im,Complex.neg_re]
  ring_nf

theorem nested_shadow (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hy : y ∈ shadow (boost r (plane x))) (hz : z ∈ shadow (boost s (plane y))) :
    z ∈ shadow (boost (s*r) (plane x)) := by
  rcases le_total 0 x.im with h|h
  · exact nested hs hr h hy hz
  exact (mirror _ _ _).mp (nested hs hr (by simpa using h)
    ((mirror _ _ _).mpr hy) ((mirror _ _ _).mpr hz))

theorem reverse_shadow (r : ℝ) (x : ℂ) :
    shadow (boost r⁻¹ (plane x)) = shadow (boost r (plane x)) := by
  ext z
  simp only [mem_shadow,boost,plane,spacelike,div_eq_inv_mul,inv_inv]
  ring_nf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
