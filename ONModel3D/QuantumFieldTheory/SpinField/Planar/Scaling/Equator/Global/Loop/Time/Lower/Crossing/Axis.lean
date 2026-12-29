module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Match
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use a narrow strip to remove the unknown maximum along the common imaginary axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Crossing

open Set Filter Real
open scoped Topology

variable {A B M d w H : ℝ} {z : ℂ}
variable {f g h : ℂ → ℂ}

theorem Match.narrow (m : Match A B d H f g) (hm : 0 ≤ M) (ha : AxisBound A M H f)
    (hw : 0 < w) (hle : w ≤ d) (he : A*(d*w) = 1) (h₁ : A*w^2 ≤ 1)
    (hr : z.re = w) (hi : |z.im| ≤ H) :
    ‖f z‖ * ‖tilt A 0 z‖ ≤ M/2 + 4*B := by
  have hz : z ∈ box 0 d H := ⟨hr.symm ▸ hw.le,hr.symm ▸ hle,hi⟩
  have h := m.compare hm ha z hz
  rw [hr,he] at h
  have hB := m.nonneg
  have hg := mul_le_mul (m.bound z hz)
    (narrow_weight m.pos.le h₁ (by rw [hr] : z.re^2 ≤ w^2)) (norm_nonneg _) hB
  have he' := mul_le_mul_of_nonneg_left exp_neg_one_lt_half.le
    (by positivity : 0 ≤ M+2*B)
  have hsub := mul_le_mul_of_nonneg_right
    (norm_sub_norm_le (f z) (g z)) (norm_nonneg (tilt A 0 z))
  linarith only [h,hg,he',hsub]

theorem Match.axis (m : Match A B d H f g) (n : Match A B d H (fun z => f (-z)) h) :
    AxisBound A (8*B) H f := by
  have hd := m.width
  have hB := m.nonneg
  have hH := (mul_pos two_pos hd).trans_le m.height
  have hc := m.continuous.mul (tilt_diff A 0).continuous.continuousOn
  have hf := m.holomorphic.mul (tilt_diff A 0).differentiableOn
  obtain ⟨M,hm,hmax,y,hy,he⟩ := axis_max (neg_nonpos.mpr hd.le) hd.le hH.le hc
  have ha : AxisBound A M H f := by
    intro z hr hi
    have heq : (z.im : ℂ) * Complex.I = z := by
      simpa only [hr,Complex.ofReal_zero,zero_add] using Complex.re_add_im z
    have h := hmax z.im hi
    simpa only [heq,Pi.mul_apply,norm_mul] using h
  obtain ⟨w,hw,hle,hw₁,hw₂⟩ := narrow_width hd m.pos m.scale
  have hbox : box (-w) w H ⊆ box (-d) d H :=
    fun _ h => ⟨(neg_le_neg hle).trans h.1,h.2.1.trans hle,h.2.2⟩
  have hcore : core (-w) w H ⊆ core (-d) d H :=
    fun _ h => ⟨(neg_le_neg hle).trans_lt h.1,h.2.1.trans_le hle,h.2.2⟩
  have hb (z : ℂ) (hz : z ∈ box (-w) w H)
      (he : z.re = -w ∨ z.re = w ∨ |z.im| = H) :
      ‖f z * tilt A 0 z‖ ≤ M/2 + 4*B := by
    rw [norm_mul]
    rcases he with he|he|he
    · have hr : (-z).re = w := by simp [he]
      have h := n.narrow hm ha.reflect hw hle hw₁ hw₂ hr (by simpa using hz.2.2)
      simpa [tilt_norm] using h
    · exact m.narrow hm ha hw hle hw₁ hw₂ he hz.2.2
    · have hz' := hbox hz
      have hs : z.re^2 ≤ d^2 := sq_le_sq.mpr (by rw [abs_of_pos hd]; exact abs_le.mpr ⟨hz'.1,hz'.2.1⟩)
      have h := cap_weight m.pos.le hB hs (by rw [zero_mul]; exact sq_nonneg _ : 0*z.re ≤ d^2)
        (cap_sq hd m.height he) (m.growth _ hz')
      linarith only [h,hB,hm]
  have hh := box_bound (neg_lt_self hw) hH (by positivity) (hc.mono hbox) (hf.mono hcore) hb
  have hz : (y : ℂ)*Complex.I ∈ box (-w) w H := by
    simp [box,hy,hw.le]
  have hbound : M ≤ 8*B := by
    have h := hh _ hz
    rw [he] at h
    linarith only [h]
  exact fun z hr hi => (ha z hr hi).trans hbound

theorem Match.real (m : Match A B d H f g) (n : Match A B d H (fun z => f (-z)) h)
    {x : ℝ} (hx : 0 ≤ x) (hd : x ≤ d) :
    ‖f x - g x‖ ≤ 10*B * exp (-(A*(d*x))) := by
  have hB := m.nonneg
  have hH := (mul_pos two_pos m.width).le.trans m.height
  have hz : (x : ℂ) ∈ box 0 d H := ⟨hx,hd,by simpa using hH⟩
  have h := m.compare (by positivity : 0 ≤ 8*B) (m.axis n) x hz
  have hs : 1 ≤ ‖tilt A 0 x‖ := by
    rw [tilt_norm,Complex.ofReal_im,Complex.ofReal_re,zero_pow (by decide : 2 ≠ 0),
      sub_zero,zero_mul,add_zero,one_le_exp_iff]
    exact mul_nonneg m.pos.le (sq_nonneg _)
  rw [show 8*B+2*B = 10*B by ring,Complex.ofReal_re] at h
  exact (le_mul_of_one_le_right (norm_nonneg _) hs).trans h

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
