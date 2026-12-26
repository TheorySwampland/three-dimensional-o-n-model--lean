module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Column.Definition
import Mathlib.Algebra.QuadraticDiscriminant

/-! The two angular charges in `center/pair.md` (3). Their Gram inequality
survives averaging over the radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Column

open LeeYang MeasureTheory PhaseDiagram Moderate
open LayerBridge.Capacity (mean_add mean_const_mul)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {J : E → ℝ} {g : I → ℝ} {u v : E → I} {H A B F : (I → Spin N) → ℝ}

private theorem form {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : w^2 ≤ u*v) (x : ℝ) :
    0 ≤ u*(x*x) + 2*w*x + v := by
  rcases hu.eq_or_lt with h|h
  · rw [← h, zero_mul] at hw
    have hz : w = 0 := by nlinarith only [hw]
    simp [← h,hz,hv]
  · apply nonneg_of_mul_nonneg_right _ h
    linarith only [sq_nonneg (u*x+w), hw]

theorem mean_gram (hH : Continuous H) (hA : Continuous A) (hB : Continuous B)
    (hF : Continuous F) (ha : ∀ σ, 0 ≤ A σ) (hb : ∀ σ, 0 ≤ B σ)
    (hf : ∀ σ, F σ ^ 2 ≤ A σ * B σ) : mean H F ≤ √(mean H A * mean H B) := by
  have he (x : ℝ) : 0 ≤ mean H A * (x*x) + 2*mean H F*x + mean H B := by
    have h₁ := hA.const_mul (x*x)
    have h₂ := hF.const_mul (2*x)
    have h : 0 ≤ mean H (fun σ => ((x*x)*A σ + 2*x*F σ) + B σ) := by
      apply Record.mean_nonneg
      intro σ
      linarith only [form (ha σ) (hb σ) (hf σ) x]
    rw [mean_add H (h₁.fun_add h₂) hB hH, mean_add H h₁ h₂ hH, mean_const_mul, mean_const_mul] at h
    linarith only [h]
  have h := discrim_le_zero he
  rw [discrim] at h
  exact Real.le_sqrt_of_sq_le (by linarith only [h])

open Large.Plane (magnet radius bracket split charge coupling_nonneg bracket_character
  radius_nonneg radius_le_one continuous_re continuous_re_mul continuous_im abs_bracket_le
  bracket_add bracket_const_mul)

theorem magnet_le_one (a b : Fin N) (u v : E → I) (J : E → ℝ) (g : I → ℝ)
    (σ : I → Spin N) (j : I) : magnet a b u v J g σ j ≤ 1 := by
  have h : |bracket a b u v J g σ (fun x => XY.re (x j))| ≤ 1 :=
    abs_bracket_le (continuous_re j) fun _ => (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)
  exact (mul_le_of_le_one_right (radius_nonneg _) ((le_abs_self _).trans h)).trans (radius_le_one _)

theorem angular_gram (hJ : ∀ e, 0 ≤ J e) (hg : ∀ i, 0 ≤ g i) (σ : I → Spin N) (i j : I) :
    (magnet a b u v J g σ j * magnet a b u v J g σ i)^2 ≤
      split a b u v J g σ i j * (split a b u v J g σ i j + 2*Large.Plane.pair a b u v J g σ i j) := by
  let L := bracket a b u v J g σ
  let S := L (fun x => XY.re (x i*x j))
  let K := L (fun x => XY.im (x i)*XY.im (x j))
  have he : L (fun x => XY.re (x j / x i)) = S + 2*K := by
    have h (x : I → Circle) : XY.re (x j / x i) =
        XY.re (x i*x j) + 2*(XY.im (x i)*XY.im (x j)) := by
      rw [XY.real_div, XY.real_mul]
      ring
    simp only [h]
    exact (bracket_add (continuous_re_mul i j)
      (continuous_const.mul ((continuous_im i).mul (continuous_im j)))).trans
      (congrArg _ (bracket_const_mul _ _))
  have hh := XY.fourier_pair_le (charge u v) (coupling_nonneg (a := a) (b := b) u v hJ hg σ)
    (XY.evaluation i) (XY.evaluation j)
  simp only [← bracket_character] at hh
  change L (fun x => XY.re (x i)) ^ 2 * L (fun x => XY.re (x j)) ^ 2 ≤
    S * L (fun x => XY.re (x j / x i)) at hh
  rw [he] at hh
  let r := radius a b (σ i) * radius a b (σ j)
  change (radius a b (σ j) * L _ * (radius a b (σ i) * L _))^2 ≤ r*S * (r*S+2*(r*K))
  convert mul_le_mul_of_nonneg_left hh (sq_nonneg r) using 1 <;> unfold r <;> ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Column
end
