module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Spatial coordinates and the two margins of the corner disc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner

def distance (a b : ℝ) : ℝ := Real.sqrt (a^2+b^2)

def z (a r : ℝ) (ζ : ℂ) : ℂ := (a:ℂ) * (1+(r:ℂ)*ζ)

def w (b r : ℝ) (ζ : ℂ) : ℂ := (b:ℂ) * (1-(r:ℂ)*ζ)

def A (a b r : ℝ) (ζ : ℂ) : ℝ := (z a r ζ).re^2-(w b r ζ).im^2

def B (a b r : ℝ) (ζ : ℂ) : ℝ := (w b r ζ).re^2-(z a r ζ).im^2

theorem distance_pos {a b : ℝ} (ha : 0 < a) : 0 < distance a b := by
  unfold distance
  exact Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg _))

theorem z_re (a r : ℝ) (ζ : ℂ) : (z a r ζ).re = a*(1+r*ζ.re) := by
  simp [z,Complex.mul_re]

theorem z_im (a r : ℝ) (ζ : ℂ) : (z a r ζ).im = a*(r*ζ.im) := by
  simp [z,Complex.mul_im]

theorem w_re (b r : ℝ) (ζ : ℂ) : (w b r ζ).re = b*(1-r*ζ.re) := by
  simp [w,Complex.mul_re]

theorem w_im (b r : ℝ) (ζ : ℂ) : (w b r ζ).im = -(b*(r*ζ.im)) := by
  simp [w,Complex.mul_im]

theorem norm_sq (ζ : ℂ) : ‖ζ‖^2 = ζ.re^2+ζ.im^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

theorem dot (a b r : ℝ) (ζ : ℂ) :
    (z a r ζ).re*(w b r ζ).re+(z a r ζ).im*(w b r ζ).im = a*b*(1-r^2*‖ζ‖^2) := by
  rw [z_re,z_im,w_re,w_im,norm_sq]
  ring

theorem interior_pos {a b r : ℝ} {ζ : ℂ} (ha : 0 < a) (hb : 0 < b)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hζ : ‖ζ‖ ≤ 1) :
    0 < (z a r ζ).re ∧ 0 < (w b r ζ).re ∧ 0 < max (A a b r ζ) (B a b r ζ) := by
  have htn : 0 ≤ r*‖ζ‖ := mul_nonneg hr0 (norm_nonneg _)
  have ht : r*‖ζ‖ < 1 := (mul_le_of_le_one_right hr0 hζ).trans_lt hr1
  have hx := Complex.abs_re_le_norm ζ
  have hp : 0 < (z a r ζ).re := by
    rw [z_re]
    apply mul_pos ha
    linarith only [ht,mul_le_mul_of_nonneg_left ((abs_le.mp hx).1) hr0]
  have hq : 0 < (w b r ζ).re := by
    rw [w_re]
    apply mul_pos hb
    linarith only [ht,mul_le_mul_of_nonneg_left ((abs_le.mp hx).2) hr0]
  refine ⟨hp,hq,?_⟩
  have hd : 0 < (z a r ζ).re*(w b r ζ).re+(z a r ζ).im*(w b r ζ).im := by
    rw [dot, ← mul_pow]
    have ht₂ : (r*‖ζ‖)^2 < 1 := by simpa only [one_pow] using (sq_lt_sq₀ htn zero_le_one).2 ht
    exact mul_pos (mul_pos ha hb) (sub_pos.mpr ht₂)
  by_contra! hn
  have hA : (z a r ζ).re ≤ |(w b r ζ).im| := by
    apply (sq_le_sq₀ hp.le (abs_nonneg _)).1
    rw [sq_abs]
    exact sub_nonpos.mp ((le_max_left _ _).trans hn)
  have hB : (w b r ζ).re ≤ |(z a r ζ).im| := by
    apply (sq_le_sq₀ hq.le (abs_nonneg _)).1
    rw [sq_abs]
    exact sub_nonpos.mp ((le_max_right _ _).trans hn)
  have hi : (w b r ζ).im*(z a r ζ).im ≤ 0 := by
    rw [z_im,w_im,show -(b*(r*ζ.im))*(a*(r*ζ.im)) = -(a*b*(r*ζ.im)^2) by ring]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _))
  have hm := mul_le_mul hA hB hq.le (abs_nonneg _)
  rw [← abs_mul,abs_of_nonpos hi,mul_comm (w b r ζ).im] at hm
  linarith only [hd,hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner
end
