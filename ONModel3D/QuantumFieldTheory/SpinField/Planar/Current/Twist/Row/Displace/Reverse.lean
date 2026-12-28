module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave.Variation
public import Mathlib.Analysis.Calculus.MeanValue

/-! A single random wave reverses a nearly transverse comparison
with a fixed probability. The variation error is paid on the length
of the displacement, even for two very close points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace

open NonGaussian.Height.Wave (Space Coeff field phi Variation norm_phi_sub_le norm_phi_lipschitz)
open NonGaussian.Height.Normal (Pair Form cube coeff)
open Metric

def unit (A : Form) := ‖A‖⁻¹ • A

variable {F : Space → ℝ} {A : Form} {x y c : Space} {θ d : ℝ} {n : ℕ}

theorem unit_norm (hA : 0 < ‖A‖) : ‖unit A‖ = 1 := by
  rw [unit,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hA.ne']

theorem project (hA : 0 < ‖A‖) (x : Space) : (unit A) x * ‖A‖ = A x := by
  change ‖A‖⁻¹ * A x * ‖A‖ = _
  field_simp

theorem phase_limit (hA : ‖A‖ = 1) (hd : 0 < d)
    (h₀ : 0 < ‖x-y‖) (h₁ : ‖x-y‖ ≤ 3*d) (hθ : 0 ≤ θ)
    (h : -(θ/500) * ‖x-y‖ ≤ A (x-y)) :
    ∃ p : Pair, ∀ q ∈ Metric.ball p (1/10000:ℝ),
      q ∈ cube ∧ θ/60 * ‖x-y‖ ≤ A (phi (coeff q) θ d x - phi (coeff q) θ d y) := by
  have he : ‖d⁻¹ • x - d⁻¹ • y‖ = ‖x-y‖ / d := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_eq_inv_mul]
  obtain ⟨p,hp⟩ := robust (x := d⁻¹ • x) (y := d⁻¹ • y) hA
    (he.symm ▸ div_pos h₀ hd) (by rw [he]; exact (div_le_iff₀ hd).mpr h₁)
  refine ⟨p,fun q hq => ⟨(hp q hq).1,?_⟩⟩
  have hu := (hp q hq).2
  rw [he] at hu
  rw [phi,phi,add_sub_add_comm,← smul_sub,map_add,map_smul,smul_eq_mul]
  refine le_trans ?_ (add_le_add h (mul_le_mul_of_nonneg_left hu (mul_nonneg hθ hd.le)))
  rw [show θ*d*(‖x-y‖/d/50) = θ*‖x-y‖/50 by field_simp]
  linarith only [mul_nonneg hθ h₀.le]


theorem turn (hF : Variation F n (θ/10000)) (hθ : θ ∈ Set.Ioc (0:ℝ) (1/10000))
    (hx : ‖x-c‖ ≤ 2*(2:ℝ)^n) (hy : ‖y-c‖ ≤ 2*(2:ℝ)^n)
    (h₀ : 0 < ‖x-y‖) (h₁ : ‖x-y‖ ≤ 3*(2:ℝ)^n)
    (h : -(θ/500) * ‖x-y‖ ≤ unit (fderiv ℝ F c) (x-y)) :
    ∃ p : Pair, ∀ q ∈ Metric.ball p (1/10000:ℝ), q ∈ cube ∧
      θ/100 * ‖x-y‖ * ‖fderiv ℝ F c‖ ≤
        F (phi (coeff q) θ (2^n) x) - F (phi (coeff q) θ (2^n) y) := by
  let d := (2:ℝ)^n
  let B := fderiv ℝ F c
  have hB := hF.pos c
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨p,hp⟩ := phase_limit (unit_norm hB) hd h₀ h₁ hθ.1.le h
  refine ⟨p,fun q hq => ⟨(hp q hq).1,?_⟩⟩
  let f := phi (coeff q) θ d
  have ha : θ ≤ 1/10000 := hθ.2
  have hin (w : Space) (hw : ‖w-c‖ ≤ 2*d) : f w ∈ closedBall c (3*d) := by
    rw [mem_closedBall,dist_eq_norm_sub]
    refine (norm_sub_le_norm_sub_add_norm_sub _ w _).trans ?_
    exact (add_le_add (norm_phi_sub_le _ hθ.1.le hd w) hw).trans
      (by linarith only [mul_le_mul_of_nonneg_right ha hd.le,hd])
  have he (w : Space) (hw : w ∈ closedBall c (3*d)) :
      ‖fderiv ℝ F w - B‖ ≤ 3*(θ/10000)*‖B‖ := by
    rw [mem_closedBall,dist_eq_norm_sub] at hw
    have he' := hF.bound w c (hw.trans (mul_le_mul_of_nonneg_right (by norm_num) hd.le))
    apply le_of_mul_le_mul_right _ hd
    refine he'.trans ?_
    have hθ' := hθ.1
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity))
      (norm_nonneg _)).trans_eq (by unfold B; ring)
  have hh := (convex_closedBall c (3*d)).norm_image_sub_le_of_norm_fderiv_le'
    (fun w _ => hF.diff w) he (hin _ hy) (hin _ hx)
  rw [Real.norm_eq_abs] at hh
  have hv : ‖f x-f y‖ ≤ 2*‖x-y‖ :=
    (norm_phi_lipschitz _ hθ.1.le hd x y).trans
      (mul_le_mul_of_nonneg_right (by linarith only [ha]) h₀.le)
  have hθ' := hθ.1
  have h₂ := (abs_le.mp hh).1
  have h₃ := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 3*(θ/10000)*‖B‖)
  have h₄ := mul_le_mul_of_nonneg_right (hp q hq).2 hB.le
  rw [project hB] at h₄
  change θ/60 * ‖x-y‖ * ‖B‖ ≤ B (f x - f y) at h₄
  change θ/100 * ‖x-y‖ * ‖B‖ ≤ F (f x) - F (f y)
  linarith only [h₂,h₃,h₄,mul_nonneg (mul_nonneg hθ'.le h₀.le) (norm_nonneg B)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace
end
