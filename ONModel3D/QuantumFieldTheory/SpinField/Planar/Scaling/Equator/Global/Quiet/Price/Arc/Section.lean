module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Arc.Frame
import Mathlib.Tactic.Linarith

/-! In a narrow vertical strip, the circular base is exactly the
upper part of the open annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price.Arc

open Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop

variable {d R r h u v : ℝ} {z : ℂ}

private theorem radial_nearest (z : ℂ) (d : ℝ) : dist z (orbit d z.arg) = |‖z‖-d| := by
  have he : orbit ‖z‖ z.arg = z := by
    rw [orbit,Circle.coe_exp,Complex.norm_mul_exp_arg_mul_I]
  have hd : z - orbit d z.arg = ((‖z‖ - d : ℝ) : ℂ) * (Circle.exp z.arg : ℂ) := by
    conv_lhs => lhs; rw [← he]
    rw [orbit,orbit,Complex.ofReal_sub,sub_mul]
  rw [dist_eq_norm,hd,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs]

private theorem cosine_quarter : (3/5:ℝ) ≤ cos (π/4) := by
  rw [cos_pi_div_four]
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  nlinarith only [h,sqrt_nonneg (2:ℝ)]

private theorem cosine_lower {θ : ℝ} (h₁ : -(π/4) ≤ θ) (h₂ : θ ≤ π+π/4)
    (hn : θ ∉ Icc 0 π) : (3/5:ℝ) ≤ |cos θ| := by
  by_cases h : θ < 0
  · rw [← cos_neg θ]
    have he := cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr h.le)
      (show π/4 ≤ π by linarith only [pi_pos]) (show -θ ≤ π/4 by linarith only [h₁])
    exact cosine_quarter.trans (he.trans (le_abs_self _))
  have h' : π < θ := lt_of_not_ge fun hπ => hn ⟨le_of_not_gt h,hπ⟩
  have he := cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr h'.le)
    (show π/4 ≤ π by linarith only [pi_pos]) (show θ-π ≤ π/4 by linarith only [h₂])
  rw [show θ = (θ-π)+π by ring,cos_add_pi,abs_neg]
  exact cosine_quarter.trans (he.trans (le_abs_self _))

private theorem upper {θ : ℝ} (hr : 0 < r) (hd : 2*r ≤ d)
    (ht : θ ∈ Icc (-(π/4)) (π+π/4)) (hx : |z.re| < r/8)
    (hz : dist z (orbit d θ) < r) : 0 < z.im := by
  have hd' : 0 < d := (mul_pos two_pos hr).trans_le hd
  have hdist : ‖z-orbit d θ‖ < r := by rwa [← dist_eq_norm]
  have hre := (Complex.abs_re_le_norm _).trans_lt hdist
  rw [Complex.sub_re,orbit_re] at hre
  have hcos : |cos θ| < 3/5 := by
    have ha := abs_sub_le (d*cos θ) z.re 0
    rw [sub_zero,sub_zero,abs_sub_comm (d*cos θ) z.re,abs_mul,abs_of_pos hd'] at ha
    by_contra! hc
    have hb := mul_le_mul_of_nonneg_left hc hd'.le
    have he := mul_le_mul_of_nonneg_right hd (by norm_num : (0:ℝ) ≤ 3/5)
    linarith only [ha,hre,hx,hb,he,hr]
  have hθ : θ ∈ Icc 0 π := by
    by_contra hn
    exact hcos.not_ge (cosine_lower ht.1 ht.2 hn)
  have hsin : 1/2 < sin θ := by
    by_contra! hs
    have h₁ := pow_le_pow_left₀ (sin_nonneg_of_mem_Icc hθ) hs 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hcos.le 2
    rw [sq_abs] at h₂
    nlinarith only [sin_sq_add_cos_sq θ,h₁,h₂]
  have him := (Complex.abs_im_le_norm _).trans_lt hdist
  rw [Complex.sub_im,orbit_im] at him
  have ha := mul_lt_mul_of_pos_left hsin hd'
  have hb := mul_le_mul_of_nonneg_right hd (by norm_num : (0:ℝ) ≤ 1/2)
  linarith only [(abs_lt.mp him).1,ha,hb]

private theorem in_middle (hv : v ∈ Ioc (0:ℝ) (π/4)) (hr : 0 < r) (hR : r ≤ R)
    (hsmall : |z.re| < sin v*r) (h₁ : R < ‖z‖) (h₂ : ‖z‖ < R+2*r) (hi : 0 < z.im) :
    z ∈ region (R+r) r (π/2-v) (π/2+v) := by
  have hnorm : 0 < ‖z‖ := hr.trans_le (hR.trans h₁.le)
  have hcos : |cos z.arg| ≤ sin v := by
    rw [Complex.cos_arg (norm_pos_iff.mp hnorm),abs_div,abs_of_pos hnorm]
    exact (div_le_iff₀ hnorm).mpr (hsmall.le.trans (mul_le_mul_of_nonneg_left
      (hR.trans h₁.le) (sin_pos_of_pos_of_lt_pi hv.1 (by linarith only [hv.2,pi_pos])).le))
  have harg : z.arg ∈ Icc 0 π := ⟨Complex.arg_nonneg_iff.mpr hi.le,Complex.arg_le_pi _⟩
  have ha : π/2-v ∈ Icc 0 π := ⟨by linarith only [hv.2,pi_pos],by linarith only [hv.1,pi_pos]⟩
  have hb : π/2+v ∈ Icc 0 π := ⟨by linarith only [hv.1,pi_pos],by linarith only [hv.2,pi_pos]⟩
  refine ArcLoop.mem.mpr ⟨z.arg,⟨(strictAntiOn_cos.le_iff_ge harg ha).mp ?_,
    (strictAntiOn_cos.le_iff_ge hb harg).mp ?_⟩,?_⟩
  · rw [cos_pi_div_two_sub]
    exact (abs_le.mp hcos).2
  · rw [add_comm,cos_add_pi_div_two]
    exact (abs_le.mp hcos).1
  rw [radial_nearest,abs_lt]
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem section_mem {δ : ℝ} (hr : 0 < r) (hR : r ≤ R) (hh : 0 ≤ h) (hu : 0 < u)
    (hw : h+u ≤ 3*π/4) (hδ : δ ∈ Ioc (0:ℝ) (1/8)) (hcut : δ ≤ sin (min u (π/4)))
    (hx : |z.re| < δ*r) :
    z ∈ base (R+r) r h u ↔ R < ‖z‖ ∧ ‖z‖ < R+2*r ∧ 0 < z.im := by
  have hd : 2*r ≤ R+r := by linarith only [hR]
  have hd' : 0 < R+r := (mul_pos two_pos hr).trans_le hd
  have hg : Gap (R+r) r := ⟨hr,by linarith only [hd,hr]⟩
  rw [base_eq hg hh hu.le hw]
  constructor
  · intro hz
    obtain ⟨hl,hr'⟩ := radial_bounds hd' hz
    obtain ⟨θ,hθ,hz'⟩ := ArcLoop.mem.mp hz
    have hθ' : θ ∈ Icc (-(π/4)) (π+π/4) :=
      ⟨by linarith only [hθ.1,hw,hh],by linarith only [hθ.2,hw,hh]⟩
    have hx' : |z.re| < r/8 := hx.trans_le ((mul_le_mul_of_nonneg_right hδ.2 hr.le).trans_eq (by ring))
    exact ⟨by linarith only [hl],by linarith only [hr'],upper hr hd hθ' hx' hz'⟩
  rintro ⟨hl,hr',hi⟩
  have hv : min u (π/4) ∈ Ioc (0:ℝ) (π/4) := ⟨lt_min hu (by positivity),min_le_right ..⟩
  have hb := in_middle hv hr hR (hx.trans_le (mul_le_mul_of_nonneg_right hcut hr.le)) hl hr' hi
  exact ArcLoop.mono (sub_le_sub_left (min_le_left u (π/4)) _)
    (add_le_add_right (min_le_left u (π/4)) _) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price.Arc
end
