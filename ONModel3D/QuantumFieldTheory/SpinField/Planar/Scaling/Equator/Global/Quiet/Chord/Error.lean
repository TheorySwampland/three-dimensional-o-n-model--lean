module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Profile
import Mathlib.Tactic.Linarith

/-! A quadratic error estimate for the full chord, including pairs
which lie on different sides of the moving junction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart

variable {p t x y : ℝ} {j : End}

private theorem across {a : ℝ} {f m : ℝ → ℝ}
    (hd : |a-x| ≤ |y-x|) (he : |y-a| ≤ |y-x|)
    (h₁ : |f a - f x - m x*(a-x)| ≤ 10*(a-x)^2)
    (h₂ : |f x - f a - m a*(x-a)| ≤ 10*(x-a)^2)
    (h₃ : |f y - f a - m a*(y-a)| ≤ 10*(y-a)^2) :
    |f y - f x - m x*(y-x)| ≤ 40*(y-x)^2 := by
  by_cases h : a = x
  · subst a
    exact h₃.trans (by linarith only [sq_nonneg (y-x)])
  have hr : |m a - m x| ≤ 20*|a-x| := by
    apply le_of_mul_le_mul_right _ (abs_pos.mpr (sub_ne_zero.mpr h))
    rw [← abs_mul,mul_assoc,← sq,sq_abs]
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
      (abs_le.mp h₂).1,(abs_le.mp h₂).2]
  have hq : |(m a-m x)*(y-a)| ≤ 20*(y-x)^2 := by
    rw [abs_mul]
    refine (mul_le_mul (hr.trans (mul_le_mul_of_nonneg_left hd (by norm_num))) he
      (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_assoc,← sq,sq_abs]
  have hx := pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hy := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,sq_abs] at hx hy
  apply abs_le.mpr
  constructor <;> linarith only [hx,hy,(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₃).1,(abs_le.mp h₃).2,(abs_le.mp hq).1,(abs_le.mp hq).2]

theorem slope_bound (hp : Small p) (hb : p ≤ 1/100000) (ht : t ∈ range p j)
    (hx : x ∈ Icc 0 (2*p)) : |slope p t x| ≤ 1/32 := by
  unfold slope
  split
  · exact grade_le (hp.positive ht).ne' (front_valid hp hb ht hx)
  exact grade_le (back_ne hp ht) (back_valid hp hb ht hx)

private theorem left_error (hp : Small p) (hb : p ≤ 1/100000) (ht : t ∈ range p j)
    (hx : x ∈ Icc 0 (2*p)) (hy : y ∈ Icc 0 (2*p))
    (hx' : x ≤ meet p t) (hy' : y ≤ meet p t) :
    |profile p t y - profile p t x - slope p t x*(y-x)| ≤ 10*(y-x)^2 := by
  rw [profile_front hy',profile_front hx',slope,ite_eq_left hx']
  have hpos := hp.positive ht
  apply (pin_error hpos.ne' (front_valid hp hb ht hx) (front_valid hp hb ht hy)).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [abs_of_pos hpos,div_le_iff₀ hpos]
  linarith only [(hp.radius ht).1]

private theorem right_error (hp : Small p) (hb : p ≤ 1/100000) (ht : t ∈ range p j)
    (hx : x ∈ Icc 0 (2*p)) (hy : y ∈ Icc 0 (2*p))
    (hx' : meet p t ≤ x) (hy' : meet p t ≤ y) :
    |profile p t y - profile p t x - slope p t x*(y-x)| ≤ 10*(y-x)^2 := by
  have hm : slope p t x = tangent (other p t) (tilt p) (x-2*p) := by
    rcases hx'.eq_or_lt with rfl|h
    · rw [slope,ite_eq_left le_rfl,parallel hp ht]
    exact ite_eq_right h.not_ge
  rw [profile_back hp ht hy',profile_back hp ht hx',hm,back,back,sub_sub_sub_cancel_right]
  have he := pin_error (back_ne hp ht) (back_valid hp hb ht hx) (back_valid hp hb ht hy)
  rw [sub_sub_sub_cancel_right] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [div_le_iff₀ (abs_pos.mpr (back_ne hp ht))]
  linarith only [(other_size hp ht).1]

theorem remainder (hp : Small p) (hb : p ≤ 1/100000) (ht : t ∈ range p j)
    (hx : x ∈ Icc 0 (2*p)) (hy : y ∈ Icc 0 (2*p)) :
    |profile p t y - profile p t x - slope p t x*(y-x)| ≤ 40*(y-x)^2 := by
  have h := Ioo_subset_Icc_self (meet_mem hp ht)
  have hu : 10*(y-x)^2 ≤ 40*(y-x)^2 := by linarith only [sq_nonneg (y-x)]
  rcases le_total x (meet p t) with hx'|hx' <;> rcases le_total y (meet p t) with hy'|hy'
  · exact (left_error hp hb ht hx hy hx' hy').trans hu
  · apply across _ _ (left_error hp hb ht hx h hx' le_rfl)
      (left_error hp hb ht h hx le_rfl hx') (right_error hp hb ht h hy le_rfl hy')
    · rw [abs_of_nonneg (sub_nonneg.mpr hx'),abs_of_nonneg (sub_nonneg.mpr (hx'.trans hy'))]
      linarith only [hy']
    rw [abs_of_nonneg (sub_nonneg.mpr hy'),abs_of_nonneg (sub_nonneg.mpr (hx'.trans hy'))]
    linarith only [hx']
  · apply across _ _ (right_error hp hb ht hx h hx' le_rfl)
      (right_error hp hb ht h hx le_rfl hx') (left_error hp hb ht h hy le_rfl hy')
    · rw [abs_of_nonpos (sub_nonpos.mpr hx'),abs_of_nonpos (sub_nonpos.mpr (hy'.trans hx'))]
      linarith only [hy']
    rw [abs_of_nonpos (sub_nonpos.mpr hy'),abs_of_nonpos (sub_nonpos.mpr (hy'.trans hx'))]
    linarith only [hx']
  exact (right_error hp hb ht hx hy hx' hy').trans hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
