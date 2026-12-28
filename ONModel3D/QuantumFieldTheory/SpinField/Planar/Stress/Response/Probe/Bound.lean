module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Integral

/-! Transferring a uniform estimate at fixed probe centers to the two
integrated magnetic windows. The estimate is needed only on the two
original compact supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff


variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F G : Point 2 → Observable} {X : Observable} {f g : RealTest}
    {D E : Point 2 → Point 2 → ℝ} {B : ℝ}

theorem continuous_pair (hF : Continuous F.uncurry) (hG : Continuous G.uncurry)
    (hX : Integrable X ν.toMeasure) :
    Continuous (fun p : Point 2 × Point 2 => ∫ σ, X σ * (F p.1 σ * G p.2 σ) ∂ν.toMeasure) := by
  let J (p : Point 2 × Point 2) (σ : SpinConfiguration 2) := F p.1 σ * G p.2 σ
  have hJ : Continuous J.uncurry :=
    (hF.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
      (hG.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  exact continuousOn_univ.mp
    (continuousOn_integral_bilinear_of_locally_integrable_of_compact_support
      (ContinuousLinearMap.mul ℝ ℝ) (f := J) isCompact_univ hJ.continuousOn
      (fun _ x _ hx => (hx (Set.mem_univ x)).elim) hX.integrableOn)

theorem continuous_variation (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (b : Spacing) (u : Test) (h : ℝ) :
    Continuous (variation ν z b u h).uncurry := by
  have hc := continuous_pair (ν := ν) (continuous_speed z b h 0)
    (continuous_signal z b h) (integrable_const (1:ℝ))
  simp only [one_mul] at hc
  change Continuous (fun p : Point 2 × Point 2 =>
    u.speed * ∫ σ, speed z b h 0 p.1 σ * signal z b h p.2 σ ∂ν.toMeasure)
  exact hc.const_mul u.speed

def mass (f : RealTest) : ℝ := ∫ x, |f x|

theorem mass_nonneg (f : RealTest) : 0 ≤ mass f := integral_nonneg fun _ => abs_nonneg _

theorem integrate_error {a b : Point 2 → ℝ} (hf : HasCompactSupport ⇑f)
    (ha : Continuous a) (hb : Continuous b)
    (he : ∀ x ∈ tsupport ⇑f, |a x - b x| ≤ B) :
    |(∫ x, f x * a x) - ∫ x, f x * b x| ≤ mass f * B := by
  have hi : Integrable (fun x => f x * a x) := (f.continuous.mul ha).integrable_of_hasCompactSupport (μ := volume) hf.mul_right
  have hj : Integrable (fun x => f x * b x) := (f.continuous.mul hb).integrable_of_hasCompactSupport (μ := volume) hf.mul_right
  have hk := (f.continuous.integrable_of_hasCompactSupport (μ := volume) hf).abs
  rw [← integral_sub hi hj, ← Real.norm_eq_abs, mass, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hk.mul_const B) (.of_forall fun x => ?_)
  rw [← mul_sub, Real.norm_eq_abs, abs_mul]
  by_cases hx : f x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left (he x (subset_tsupport _ hx)) (abs_nonneg _)

theorem continuous_inner (hg : HasCompactSupport ⇑g) (hD : Continuous D.uncurry) :
    Continuous (fun x => ∫ y, g y * D x y) :=
  continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (f := fun x y => g y * D x y) hg.isCompact
    ((g.continuous.comp continuous_snd).mul hD).continuousOn
    fun _ _ _ hy => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hy) _)

theorem average_error (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (hD : Continuous D.uncurry) (hE : Continuous E.uncurry)
    (he : ∀ x ∈ tsupport ⇑f, ∀ y ∈ tsupport ⇑g, |D x y - E x y| ≤ B) :
    |average f g D - average f g E| ≤ mass f * (mass g * B) := by
  refine integrate_error hf (continuous_inner hg hD) (continuous_inner hg hE) fun x hx => ?_
  have hd : Continuous (D x) := hD.comp (continuous_const.prodMk continuous_id)
  have he' : Continuous (E x) := hE.comp (continuous_const.prodMk continuous_id)
  exact integrate_error hg hd he' (he x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
