module

public import ONModel3D.StatisticalMechanics.Cylinder.Infrared.Gradient
public import ONModel3D.StatisticalMechanics.Cylinder.Infrared.Phase
import Mathlib.Tactic

/-! Gaussian domination applied to the real and imaginary parts of a
translated difference controls all nonconstant modes, independently of the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step power power_difference)

variable {N L : ℕ+} {β ρ m t : ℝ} {r : ℕ} [NeZero r] {k : Frequency}

theorem stepTest_power (β ρ m t : ℝ) (i : Fin N) (d : Fin 3) (k : Frequency)
    (σ : Box L r → Spin N) :
    ‖phase L r k (step (prismMap (r * L.val) L.val) d) - 1‖ ^ 2 *
      Complex.normSq (fourier L r k (centered N L β ρ m r t i σ)) =
      stepTest i d (fun x => (phase L r k x).re) σ ^ 2 +
      stepTest i d (fun x => (phase L r k x).im) σ ^ 2 := by
  let D := step (prismMap (r * L.val) L.val) d
  let F := centered N L β ρ m r t i σ
  let G (x : Box L r) := F (x + D) - F x
  have he (x : Box L r) : G x = (σ (x + D)).val i - (σ x).val i := by
    simp only [G, F, centered, sub_sub_sub_cancel_right]
  have hr : (fourier L r k G).re = stepTest i d (fun x => (phase L r k x).re) σ := by
    simp only [fourier_eq, Complex.re_sum, Complex.re_ofReal_mul, he, stepTest]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hi : (fourier L r k G).im = stepTest i d (fun x => (phase L r k x).im) σ := by
    simp only [fourier_eq, Complex.im_sum, Complex.im_ofReal_mul, he, stepTest]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [← Complex.normSq_eq_norm_sq, ← hr, ← hi, sq, sq, ← Complex.normSq_apply]
  exact (power_difference F D (residue L r k)).symm

theorem spectrum_step (hβ : 0 < β) (hL : Even L.val) (i : Fin N) (d : Fin 3) (k : Frequency) :
    ‖phase L r k (step (prismMap (r * L.val) L.val) d) - 1‖ ^ 2 *
      spectrum N L β ρ m r t i k ≤ 8 / β := by
  let f (x : Box L r) := (phase L r k x).re
  let g (x : Box L r) := (phase L r k x).im
  have hf (x : Box L r) : |f x| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (phase_norm k x)
  have hg (x : Box L r) : |g x| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq (phase_norm k x)
  have hi (a : Box L r → ℝ) : Integrable (fun σ => stepTest i d a σ ^ 2)
      (ensemble N L β ρ m r t) :=
    ((continuous_stepTest i d a).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [spectrum, ← mul_div_assoc, div_le_iff₀ (volume_pos L (NeZero.pos r)), ← integral_const_mul]
  simp_rw [stepTest_power]
  rw [integral_add (hi f) (hi g)]
  refine (add_le_add (stepTest_square hβ hL i d hf)
    (stepTest_square hβ hL i d hg)).trans_eq ?_
  ring

theorem spectrum_nonzero_le (hβ : 0 < β) (hL : Even L.val) (i : Fin N)
    (hk : fundamental L r k) (hne : k ≠ 0) :
    spectrum N L β ρ m r t i k / (L.val : ℝ)^2 ≤
      ((r : ℝ)^2 * (8 / β)) / height k ^ 2 := by
  obtain ⟨d,hd⟩ := height_step hk hne
  let A := ‖phase L r k (step (prismMap (r * L.val) L.val) d) - 1‖
  have h := spectrum_step (ρ := ρ) (m := m) (t := t) (r := r) hβ hL i d k
  rw [div_le_div_iff₀ (pow_pos (width_pos L) _) (pow_pos (height_pos k) _)]
  calc
    _ ≤ spectrum N L β ρ m r t i k * ((r : ℝ) * L.val * A)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (height_pos k).le hd 2)
        (spectrum_nonneg _ _ _ _ _ _ _ _ _)
    _ = (r : ℝ)^2 * (A^2 * spectrum N L β ρ m r t i k) * (L.val : ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (sq_nonneg _)) (sq_nonneg _)

theorem scaled_nonzero_le (hβ : 0 < β) (hρ : 0 < ρ) (hL : Even L.val) (i : Fin N)
    (hk : fundamental L r k) (hne : k ≠ 0) :
    scaledSpectrum N L β ρ m r t i k ≤
      (ρ / m^2 * ((r : ℝ)^2 * (8 / β))) / height k ^ 2 := by
  rw [scaledSpectrum, mul_div_assoc (ρ / m^2)]
  exact mul_le_mul_of_nonneg_left (spectrum_nonzero_le hβ hL i hk hne) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
