module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.HelmholtzWave
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Newton

/-! The Newton pairing in momentum space. It is positive, and on the divergence of
a vector test it is at most the square norm of the test. The square norm itself is
read from the pairing with the negative Laplacian. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.OrderedPhase.Spectral
open QuantumFieldTheory.SpinField.Critical

theorem newtonPair_nonneg {f : RealTest} (hf : HasCompactSupport (⇑f)) : 0 ≤ newtonPair f f := by
  have h := integral_inverse_square_window f hf
  have h0 : 0 ≤ ∫ q : Point 2, (1 / (∑ i, (q i)^2)) * ‖windowTransform f q‖^2 :=
    integral_nonneg fun q => by positivity
  rw [h] at h0
  exact nonneg_of_mul_nonneg_right h0 (by positivity)

private theorem sum_sq_pos {q : Point 2} (hq : 0 < ‖q‖) : 0 < ∑ i, (q i)^2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (norm_pos_iff.mp hq)
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _,
    sq_pos_of_ne_zero hi⟩

/-- Plancherel's identity for compactly supported real tests. -/
theorem integral_windowTransform_sq {f : RealTest} (hf : HasCompactSupport (⇑f)) :
    Integrable (fun q => ‖windowTransform f q‖^2) ∧
      (∫ q, ‖windowTransform f q‖^2) = (2 * Real.pi)^3 * ∫ y, f y * f y := by
  let g : RealTest := div (grad f)
  have hg : HasCompactSupport (⇑g) := compact_div (compact_grad hf)
  have hfg : HasCompactSupport (⇑(f + g)) := hf.add hg
  let W (h : RealTest) (q : Point 2) := (1 / (∑ i, (q i)^2)) * ‖windowTransform h q‖^2
  have he : (fun q => ‖windowTransform f q‖^2) =ᵐ[volume]
      fun q => -(W (f + g) q - W f q - W g q) / 2 := by
    filter_upwards [ae_frequency_pos] with q hq
    have hp := sum_sq_pos hq
    have h1 : windowTransform (f + g) q =
        ((1 - ∑ i, (q i)^2 : ℝ) : ℂ) * windowTransform f q := by
      rw [windowTransform_add, windowTransform_div_grad]
      push_cast
      ring
    simp only [W, h1, g, windowTransform_div_grad, norm_mul, norm_neg, Complex.norm_real, mul_pow,
      Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  have hi (h : RealTest) (hh : HasCompactSupport (⇑h)) : Integrable (W h) :=
    integrable_heat_frequency h hh
  have hI := ((((hi _ hfg).sub (hi _ hf)).sub (hi _ hg)).neg).div_const 2
  refine ⟨hI.congr he.symm, ?_⟩
  have hs : Integrable fun q => W (f + g) q - W f q := (hi _ hfg).sub (hi _ hf)
  rw [integral_congr_ae he, integral_div, integral_neg, integral_sub hs (hi _ hg),
    integral_sub (hi _ hfg) (hi _ hf)]
  simp only [W]
  rw [integral_inverse_square_window _ hfg, integral_inverse_square_window _ hf,
    integral_inverse_square_window _ hg, newtonPair_polarization, newtonPair_symm f g,
    newtonPair_div_grad]
  ring

/-- The Newton pairing of a divergence keeps only the gradient part. -/
theorem newtonPair_div_le {u : Fin 3 → RealTest} (hu : Compact u) :
    newtonPair (div u) (div u) ≤ dot u u := by
  have hp : 0 < (2 * Real.pi)^3 := by positivity
  refine le_of_mul_le_mul_left ?_ hp
  rw [← integral_inverse_square_window _ (compact_div hu), dot, Finset.mul_sum]
  simp only [← (integral_windowTransform_sq (hu _)).2]
  rw [← integral_finsetSum _ fun i _ => (integral_windowTransform_sq (hu i)).1]
  refine integral_mono_ae (integrable_heat_frequency _ (compact_div hu))
    (integrable_finsetSum _ fun i _ => (integral_windowTransform_sq (hu i)).1) ?_
  filter_upwards [ae_frequency_pos] with q hq
  have hs := sum_sq_pos hq
  rw [windowTransform_div, norm_mul, norm_neg, Complex.norm_I, one_mul, one_div,
    inv_mul_le_iff₀ hs]
  have h1 : ‖∑ i, (q i : ℂ) * windowTransform (u i) q‖ ≤
      ∑ i, |q i| * ‖windowTransform (u i) q‖ :=
    norm_sum_le_of_le _ fun i _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
  simp only [sq_abs]

/-- The Cauchy–Schwarz inequality of the Newton pairing. -/
theorem newtonPair_sq_le {f g : RealTest} (hf : HasCompactSupport (⇑f))
    (hg : HasCompactSupport (⇑g)) :
    newtonPair f g ^ 2 ≤ newtonPair f f * newtonPair g g := by
  have h (t : ℝ) : 0 ≤ newtonPair f f * (t * t) + (2 * newtonPair f g) * t + newtonPair g g := by
    have h1 := newtonPair_nonneg (f := t • f + g) (hf.smul_left.add hg)
    rw [newtonPair_polarization, newtonPair_smul_left, newtonPair_smul_left,
      newtonPair_smul_right] at h1
    linarith only [h1]
  have h2 := discrim_le_zero h
  rw [discrim] at h2
  linarith only [h2]

theorem newtonPair_div_sq_le {w : Fin 3 → RealTest} {f : RealTest} (hw : Compact w)
    (hf : HasCompactSupport (⇑f)) :
    newtonPair (div w) f ^ 2 ≤ dot w w * newtonPair f f :=
  (newtonPair_sq_le (compact_div hw) hf).trans
    (mul_le_mul_of_nonneg_right (newtonPair_div_le hw) (newtonPair_nonneg hf))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
