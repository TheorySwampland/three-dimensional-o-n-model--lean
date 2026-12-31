module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Motion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A disk can be read by the positive intersection of its
boundary with any ray. Use one fixed pair of angles when varying the
radial parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Real Set Metric

def exit (θ d u v r : ℝ) :=
  let a := offset θ d r
  a*cos (v-u) + √(size θ d r ^ 2 - (a*sin (v-u))^2)

def point (θ d u v r : ℝ) := exit θ d u v r • unit v

theorem on_ray (a b u v : ℝ) :
    dist (b • unit v) (a • unit u)^2 =
      b^2 - 2*b*a*cos (v-u) + a^2 := by
  rw [Complex.dist_eq,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,norm_smul,norm_smul,unit_norm,unit_norm,mul_one,mul_one,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,cos_sub]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.smul_re,Complex.smul_im,
    smul_eq_mul,unit]
  ring

variable {θ d u v r s : ℝ}

namespace Data

theorem offset_bounds (h : Data θ d r) : offset θ d r ∈ Ioc (0:ℝ) (1/1000) :=
  ⟨by linarith only [h.gap.1,h.turn.1],h.gap.2.trans h.turn.2⟩

theorem radical (h : Data θ d r) (w : ℝ) :
    (offset θ d r * sin w)^2 ≤ size θ d r ^ 2 := by
  have hh := h.offset_bounds
  rw [← sq_abs (offset θ d r * sin w),abs_mul,abs_of_pos hh.1]
  exact pow_le_pow_left₀ (mul_nonneg hh.1.le (abs_nonneg _))
    ((mul_le_of_le_one_right hh.1.le (abs_sin_le_one _)).trans
      (by linarith only [hh.2,h.range.1])) _

theorem ray (h : Data θ d r) (u v : ℝ) :
    dist (point θ d u v r) (post θ d u r) = size θ d r := by
  apply (sq_eq_sq₀ dist_nonneg (show 0 ≤ size θ d r by linarith only [h.range.1])).mp
  rw [point,post,on_ray]
  unfold exit
  dsimp only
  have hh := Real.sq_sqrt (sub_nonneg.mpr (h.radical (v-u)))
  linarith only [hh,congrArg (fun t => offset θ d r ^ 2 * t) (sin_sq_add_cos_sq (v-u))]

theorem exit_pos (h : Data θ d r) (u v : ℝ) : 0 < exit θ d u v r := by
  have ht := h.offset_bounds
  have hr := (Real.sq_sqrt (sub_nonneg.mpr (h.radical (v-u))))
  have hh := congrArg (fun t => offset θ d r ^ 2 * t) (sin_sq_add_cos_sq (v-u))
  let w := offset θ d r*cos (v-u)
  have hv : |w| < √(size θ d r ^ 2 - (offset θ d r*sin (v-u))^2) := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (sqrt_nonneg _),sq_abs]
    unfold w
    linarith only [hr,hh,pow_le_pow_left₀ ht.1.le ht.2 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/100) h.range.1 2]
  unfold exit
  dsimp only
  have he := (neg_le_abs _).trans_lt hv
  unfold w at he
  linarith only [he]

theorem point_norm (h : Data θ d r) (u v : ℝ) :
    ‖point θ d u v r‖ = exit θ d u v r := by
  rw [point,norm_smul,unit_norm,mul_one,Real.norm_of_nonneg (h.exit_pos u v).le]

theorem ray_gap (h : Data θ d r) (u v : ℝ) :
    |exit θ d u v r - size θ d r| ≤ offset θ d r := by
  rw [← h.point_norm u v,← h.ray u v,← h.norm u,dist_comm (point θ d u v r)]
  simpa only [dist_zero_left] using
    abs_dist_sub_le 0 (post θ d u r) (point θ d u v r)

theorem ray_bounds (h : Data θ d r) (u v : ℝ) :
    exit θ d u v r ∈ Icc (2/25) (1/2) := by
  have hh := abs_le.mp (h.ray_gap u v)
  exact ⟨by linarith only [hh.1,h.offset_bounds.2,h.range.1],
    by linarith only [hh.2,h.offset_bounds.2,h.range.2]⟩

end Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
