module

public import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic

/-! Two-point Schwarz–Pick comparison in the upper half-plane.
Only the center of the two Cayley coordinates is required to have
positive imaginary part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Pick

open Filter Metric Complex
open scoped Topology ComplexConjugate

variable {x y z w : ℂ} {F : ℂ → ℂ}

private def disk (x z : ℂ) := (z - x) / (z - conj x)

private def liftPoint (x w : ℂ) := (x - w * conj x) / (1-w)

private theorem chord (x z : ℂ) :
    ‖z - conj x‖^2 = ‖z-x‖^2 + 4*x.im*z.im := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.conj_re,Complex.conj_im]
  ring

private theorem denominator (hx : 0 < x.im) (hz : 0 ≤ z.im) : z - conj x ≠ 0 := by
  intro h
  have he := congrArg Complex.im (sub_eq_zero.mp h)
  rw [Complex.conj_im] at he
  linarith only [he,hx,hz]

private theorem disk_lt (hx : 0 < x.im) (hz : 0 < z.im) : ‖disk x z‖ < 1 := by
  rw [disk,norm_div,div_lt_one (norm_pos_iff.mpr (denominator hx hz.le))]
  refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [chord]
  exact lt_add_of_pos_right _ (by positivity)

private theorem one_sub (hw : ‖w‖ < 1) : 1-w ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h,norm_one] at hw
  exact lt_irrefl _ hw

private theorem lift_pos (hx : 0 < x.im) (hw : ‖w‖ < 1) : 0 < (liftPoint x w).im := by
  let z := liftPoint x w
  have he : z - x = w * (z - conj x) := by
    unfold z liftPoint
    field_simp [one_sub hw]
    ring
  have hn : z - conj x ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at he
    exact denominator hx hx.le (by rwa [sub_eq_zero.mp he] at hz)
  have hh : ‖z-x‖ < ‖z - conj x‖ := by
    rw [he,norm_mul]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) hw
  have h := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hh
  rw [chord] at h
  exact pos_of_mul_pos_right (by linarith only [h] : 0 < 4*x.im*z.im) (by positivity : 0 ≤ 4*x.im)

private theorem lift_disk (hx : 0 < x.im) (hz : 0 < z.im) :
    liftPoint x (disk x z) = z := by
  rw [liftPoint,div_eq_iff (one_sub (disk_lt hx hz))]
  unfold disk
  field_simp [denominator hx hz.le]
  ring

private theorem contract (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z)
    (hp : ∀ z : ℂ, 0 < z.im → 0 < (F z).im) (hx : 0 < x.im) (hy : 0 < y.im) :
    ‖disk (F x) (F y)‖ ≤ ‖disk x y‖ := by
  let g := fun w => disk (F x) (F (liftPoint x w))
  have hg : DifferentiableOn ℂ g (ball 0 1) := by
    intro w hw
    have hw' := mem_ball_zero_iff.mp hw
    have h₁ : DifferentiableAt ℂ (liftPoint x) w :=
      (differentiableAt_const _ |>.sub (differentiableAt_id.mul_const _)).div
        (differentiableAt_const _ |>.sub differentiableAt_id) (one_sub hw')
    have h₂ := (hd _ (lift_pos hx hw')).comp w h₁
    exact ((h₂.sub_const _).div (h₂.sub_const _)
      (denominator (hp x hx) (hp _ (lift_pos hx hw')).le)).differentiableWithinAt
  have hm : Set.MapsTo g (ball 0 1) (closedBall 0 1) :=
    fun w hw => mem_closedBall_zero_iff.mpr
      (disk_lt (hp x hx) (hp _ (lift_pos hx (mem_ball_zero_iff.mp hw)))).le
  have h₀ : g 0 = 0 := by simp [g,liftPoint,disk]
  have h := Complex.norm_le_norm_of_mapsTo_ball hg hm h₀ (disk_lt hx hy)
  simpa only [g,lift_disk hx hy] using h

theorem interior (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z)
    (hp : ∀ z : ℂ, 0 < z.im → 0 < (F z).im) (hx : 0 < x.im) (hy : 0 < y.im) :
    ‖F y - F x‖^2 * (x.im*y.im) ≤ ‖y-x‖^2 * ((F x).im*(F y).im) := by
  have h := contract hd hp hx hy
  rw [disk,disk,norm_div,norm_div,div_le_div_iff₀
    (norm_pos_iff.mpr (denominator (hp x hx) (hp y hy).le))
    (norm_pos_iff.mpr (denominator hx hy.le))] at h
  have hh := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,mul_pow,chord,chord] at hh
  linarith only [hh]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Pick
end
