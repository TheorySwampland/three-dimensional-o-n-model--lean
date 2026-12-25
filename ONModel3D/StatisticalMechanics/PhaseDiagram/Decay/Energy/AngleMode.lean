module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.AngleCusp
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.AngleStrip
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.SpectralCone
public import NonzeroQFT.AngularPeriod
public import NonzeroQFT.AngularStripGlue

/-! A homogeneous kernel of degree -5 has only the angular frequencies zero and
four in a coordinate plane, by cubic symmetry and the growth bound in
summable/laplacian.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory QFTInfra.Foundation Set Function
open QuantumFieldTheory.SpinField.Critical.Rotation (EnergyPoint Plane)
open QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum (place Law)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (periodic_of_real_periodic exists_entire_of_vertical_strips)

variable {B : Point 2 → ℝ} {σ : Measure EnergyPoint} {r z : ℝ}

theorem Homogeneous.axial (h : Homogeneous B) (t : ℝ) (ht : 0 < t) :
    B (place t 0) = B (place 1 0) / t^5 := by
  simpa [place_vector] using h.dilate ht (a := 1) (b := 0) (c := 0) one_ne_zero

/-- The kernel on a circle around the third axis. -/
def circle (B : Point 2 → ℝ) (r z θ : ℝ) : ℝ := B ![r*Real.cos θ,r*Real.sin θ,z]

theorem Homogeneous.circle_even (h : Homogeneous B) (r z θ : ℝ) :
    circle B r z (-θ) = circle B r z θ := by
  rw [circle,Real.cos_neg,Real.sin_neg,mul_neg,h.second,circle]

theorem Homogeneous.circle_period (h : Homogeneous B) (r z : ℝ) :
    Periodic (circle B r z) (Real.pi/2) := by
  intro θ
  rw [circle,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,mul_neg,← h.swap,h.second,circle]

theorem cos_half {x : ℝ} (hx : |x| < Real.pi/3) : 1/2 < Real.cos x := by
  rw [← Real.cos_abs,← Real.cos_pi_div_three]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hx

theorem modes_of_law (hσ : Law B σ) (h : Homogeneous B) : Modes B := by
  intro r z hr
  let T := Real.pi/2
  have hπ := Real.pi_pos
  have hT : 0 < T := by positivity
  let k (t : ℝ) : ℤ := round (t/T)
  let G (w : ℂ) := ∫ q, angleWeight r z w q ∂σ
  let F (t : ℝ) (w : ℂ) := G (w - ((k t * T : ℝ) : ℂ))
  have hk {t x : ℝ} (hx : |x-t| < Real.pi/12) : |x - k t * T| < Real.pi/3 := by
    have h₁ := abs_sub_round (t/T)
    have h₂ : |t - k t * T| ≤ Real.pi/4 := by
      have he : t - k t * T = (t/T - round (t/T)) * T := by
        rw [sub_mul,div_mul_cancel₀ _ hT.ne']
      rw [he,abs_mul,abs_of_pos hT]
      calc
        _ ≤ 1/2 * T := by gcongr
        _ = _ := by unfold T; ring
    have h₃ := abs_sub_le x t (k t * T)
    linarith
  have hre (t : ℝ) (w : ℂ) : (w - ((k t * T : ℝ) : ℂ)).re = w.re - k t * T := by
    rw [Complex.sub_re,Complex.ofReal_re]
  have him (t : ℝ) (w : ℂ) : (w - ((k t * T : ℝ) : ℂ)).im = w.im := by
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero]
  have hF (t : ℝ) : DifferentiableOn ℂ (F t)
      (ConstructiveQFT.Model.Ising3D.ScalingLimit.angularVerticalStrip t (Real.pi/12)) := by
    intro w hw
    have hh := (angleWeight_analytic (z := z) hσ hr (w := w - ((k t * T : ℝ) : ℂ))
      (by rw [hre]; exact cos_half (hk hw))).differentiableAt
    exact (DifferentiableAt.comp (f := fun w : ℂ => w - ((k t * T : ℝ) : ℂ)) w hh
      (differentiableAt_id.sub_const _)).differentiableWithinAt
  have hv (t x : ℝ) (hx : |x-t| < Real.pi/12) : F t x = (circle B r z x : ℂ) := by
    have hh := angleWeight_real (z := z) hσ hr
      ((by norm_num : (0:ℝ) < 1/2).trans (cos_half (hk hx)))
    unfold F G
    rw [← Complex.ofReal_sub,hh]
    exact congrArg Complex.ofReal ((h.circle_period r z).sub_int_mul_eq (k t))
  obtain ⟨H,hH,hHF,hHv⟩ := exists_entire_of_vertical_strips (fun θ => (circle B r z θ : ℂ))
    (fun _ => Real.pi/12) (fun _ => by positivity) F hF hv
  have hp : Periodic H (T : ℂ) := by
    refine periodic_of_real_periodic (Complex.analyticOnNhd_univ_iff_differentiable.mpr hH) ?_
    intro θ
    change H ((θ + T : ℝ) : ℂ) = H (θ : ℂ)
    rw [hHv,hHv,h.circle_period r z θ]
  refine quarter (p := circle B r z) (b := 5) (C := B (place 1 0) / (r/2)^5)
    (h.circle_even r z) (by norm_num) hH hp (fun w => ?_) hHv
  have hw : |w.re - w.re| < Real.pi/12 := by
    rw [sub_self,abs_zero]
    positivity
  rw [hHF w.re hw]
  have hh := angleWeight_bound (z := z) hσ h.axial hr (w := w - ((k w.re * T : ℝ) : ℂ))
    (by rw [hre]; exact (cos_half (hk hw)).le)
  rwa [him] at hh

/-- Only the angular frequencies zero and four survive. -/
theorem modes (h : Homogeneous B) : Modes B := by
  obtain ⟨σ,hσ⟩ := law h
  exact modes_of_law hσ h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
