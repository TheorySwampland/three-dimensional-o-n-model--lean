module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Front.Time
public import UniqueCFT.Entropy.Loop.Annulus

/-! Cover a disk displaced along the circular orbit. Below the line
of tangency it stays in a horizontal tube. Above that line it is
confined to a quadratic strip whose height does not depend on the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Turn

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Apron (tube' W window_tube' window_W)
open UniqueCFT.Entropy.Sweep.ArcLoop
open Front

variable {N L d r l b : ℝ} {z : ℂ}

structure Drift (d L l b : ℝ) : Prop where
  left : 0 ≤ l
  short : 2*l ≤ L
  up : 0 ≤ b
  low : b ≤ d
  circle : l^2 + b^2 = 2*d*b

theorem vertical (h : Gap d r)
    (hz : (z.re+l)^2 + (z.im+r-b)^2 < r^2) :
    -2*r + b < z.im ∧ z.im < b := by
  have hv : (z.im+r-b)^2 < r^2 := by linarith only [hz,sq_nonneg (z.re+l)]
  rw [← sq_abs, sq_lt_sq₀ (abs_nonneg _) h.pos.le, abs_lt] at hv
  constructor <;> linarith only [hv.1,hv.2]

theorem Drift.upper (k : Drift d L l b) (h : Gap d r) (hN : 0 < N) (hr : N ≤ r)
    (hz : (z.re+l)^2 + (z.im+r-b)^2 < r^2) (hy : 0 ≤ z.im) : z ∈ W N L := by
  have hb := (vertical h hz).2
  have hl : b*d ≤ l^2 := by
    linarith only [k.circle,mul_le_mul_of_nonneg_left k.low k.up]
  have hm : (z.re+l)^2 < (5*l/6)^2 := by
    by_cases ht : b ≤ r
    · have he := pow_le_pow_left₀ (sub_nonneg.mpr ht)
        (show r-b ≤ z.im+r-b by linarith only [hy]) 2
      linarith only [he,hz,k.circle,mul_le_mul_of_nonneg_right h.margin k.up,
        sq_nonneg l,sq_nonneg b]
    have he := mul_le_mul_of_nonneg_right (show r ≤ b from le_of_not_ge ht) h.pos.le
    linarith only [hz,sq_nonneg (z.im+r-b),he,hl,mul_le_mul_of_nonneg_right h.margin k.up,
      sq_nonneg l]
  rw [← sq_abs, sq_lt_sq₀ (abs_nonneg _) (by linarith only [k.left]),abs_lt] at hm
  refine ⟨by linarith only [hm.1,k.short,k.left],by linarith only [hm.2,k.left],hy,
    hb.le.trans ?_⟩
  have hd : N ≤ d := by linarith only [hr,h.pos,h.margin]
  have he := pow_le_pow_left₀ k.left (show l ≤ -6*z.re by linarith only [hm.2]) 2
  rw [div_mul_eq_mul_div,le_div_iff₀ hN]
  linarith only [mul_le_mul_of_nonneg_left hd k.up,hl,he]

theorem Drift.lower (k : Drift d L l b) (h : Gap d r)
    (hz : (z.re+l)^2 + (z.im+r-b)^2 < r^2) (hy : z.im < 0) : z ∈ tube' r L := by
  rw [time_lt h.pos]
  refine ⟨hy,?_⟩
  rw [time,div_lt_iff₀ (by linarith only [hy] : 0 < -(2*z.im))]
  have hv : (z.re+l)^2 + z.im^2 + 2*r*z.im < l^2 := by
    linarith only [hz,k.circle,mul_le_mul_of_nonneg_right
      (show r + z.im ≤ d by linarith only [h.pos,h.margin,hy]) k.up]
  rcases le_total 0 z.re with hx | hx
  · rw [span,max_eq_left (by linarith only [k.left,k.short,hx] :
      -(2*L)-z.re ≤ z.re),max_eq_right hx]
    linarith only [hv,mul_nonneg hx k.left]
  rcases le_total (-(2*L)) z.re with hx' | hx'
  · rw [span,max_eq_left (max_le hx (sub_nonpos.mpr hx'))]
    have hn := (vertical h hz).1
    linarith only [mul_neg_of_pos_of_neg (show 0 < z.im+2*r by linarith only [hn,k.up]) hy]
  rw [span,max_eq_right (hx.trans (sub_nonneg.mpr hx')),max_eq_right (sub_nonneg.mpr hx')]
  have he : -(2*L)-z.re + l ≤ -(z.re + l) := by linarith only [k.left,k.short]
  have hm := sub_nonneg.mpr hx'
  linarith only [hv,pow_le_pow_left₀ (add_nonneg hm k.left) he 2,mul_nonneg hm k.left]

theorem Drift.cover (k : Drift d L l b) (h : Gap d r) (hN : 0 < N) (hr : N ≤ r)
    (hz : (z.re+l)^2 + (z.im+r-b)^2 < r^2) : z ∈ tube' r L ∪ W N L :=
  (lt_or_ge z.im 0).elim (fun hy => Or.inl (k.lower h hz hy))
    fun hy => Or.inr (k.upper h hN hr hz hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Turn
end
