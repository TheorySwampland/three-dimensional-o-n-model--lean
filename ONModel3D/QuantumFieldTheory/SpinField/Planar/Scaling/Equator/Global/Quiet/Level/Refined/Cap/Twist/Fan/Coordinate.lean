module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In each annular circle the entry and exit supports are angular
thresholds. The entry shore belongs to the last interval of the turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan

open Real Set Metric
open Complex (I)

variable {r θ t x δ : ℝ}

theorem sine_le (hδ : 0 ≤ δ) (hx : δ ≤ x) (hu : x ≤ π-δ) : sin δ ≤ sin x := by
  rw [← sub_nonneg,sin_sub_sin]
  exact mul_nonneg (mul_nonneg zero_le_two
    (sin_nonneg_of_nonneg_of_le_pi (by linarith only [hx]) (by linarith only [hu,hδ,pi_pos])))
    (cos_nonneg_of_mem_Icc ⟨by linarith only [hx,hδ,pi_pos],by linarith only [hu]⟩)

theorem sine_lt (hδ : δ ∈ Icc (0:ℝ) 1) (hl : -π-δ < x) (hu : x < δ) :
    sin x < sin δ := by
  rw [← sub_pos,sin_sub_sin]
  exact mul_pos (mul_pos two_pos
    (sin_pos_of_pos_of_lt_pi (by linarith only [hu]) (by linarith only [hl,hδ.2,pi_gt_three])))
    (cos_pos_of_mem_Ioo ⟨by linarith only [hl],by linarith only [hu,hδ.2,pi_gt_three]⟩)

theorem sine_iff (hδ : δ ∈ Icc (0:ℝ) 1) (hl : -π-δ < x) (hu : x ≤ π-δ) :
    sin x < sin δ ↔ x < δ :=
  ⟨fun h => lt_of_not_ge fun hx => h.not_ge (sine_le hδ.1 hx hu),sine_lt hδ hl⟩

theorem start_iff (hδ : δ ∈ Icc (0:ℝ) 1) (hθ : θ ∈ Ioc (-δ) (2*π-δ)) :
    -sin δ < sin θ ↔ θ < π+δ := by
  constructor
  · intro h
    by_contra! hn
    have hi := sine_le (x := 2*π-θ) hδ.1 (by linarith only [hθ.2]) (by linarith only [hn])
    rw [sin_two_pi_sub] at hi
    linarith only [h,hi]
  intro h
  have hi := sine_lt (x := -θ) hδ (by linarith only [h]) (by linarith only [hθ.1])
  rw [sin_neg] at hi
  linarith only [hi]

def entry := ball I (sqrt 2)

def exit (t : ℝ) := ball (-(point t * I)) (sqrt 2)

theorem entry_iff (hr : 0 < r) (he : 2*r*sin δ = 1-r^2) (θ : ℝ) :
    r • point θ ∈ entry ↔ -sin δ < sin θ := by
  rw [entry,mem_ball,dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) (sqrt_nonneg _),
    sq_sqrt zero_le_two,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.smul_re,Complex.smul_im,real,imag,Complex.I_re,Complex.I_im,smul_eq_mul,smul_eq_mul]
  have ht := congrArg (fun y : ℝ => r^2*y) (sin_sq_add_cos_sq θ)
  constructor
  · intro h
    apply (mul_lt_mul_iff_right₀ (show 0 < 2*r by positivity)).mp
    linarith only [he,ht,h]
  intro h
  have hs := mul_lt_mul_of_pos_left h (show 0 < 2*r by positivity)
  linarith only [he,ht,hs]

theorem exit_iff (hr : 0 < r) (he : 2*r*sin δ = 1-r^2) (θ t : ℝ) :
    r • point θ ∈ exit t ↔ sin (θ-t) < sin δ := by
  rw [exit,mem_ball,dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) (sqrt_nonneg _),
    sq_sqrt zero_le_two,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.neg_re,Complex.neg_im,Complex.mul_re,Complex.mul_im,
    Complex.smul_re,Complex.smul_im,real,imag,real,imag,Complex.I_re,Complex.I_im,
    smul_eq_mul,smul_eq_mul,sin_sub]
  have ht := congrArg (fun y : ℝ => r^2*y) (sin_sq_add_cos_sq θ)
  constructor
  · intro h
    apply (mul_lt_mul_iff_right₀ (show 0 < 2*r by positivity)).mp
    linarith only [he,ht,h,sin_sq_add_cos_sq t]
  intro h
  have hs := mul_lt_mul_of_pos_left h (show 0 < 2*r by positivity)
  linarith only [he,ht,hs,sin_sq_add_cos_sq t]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan
end
