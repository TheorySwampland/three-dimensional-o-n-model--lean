module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Smoothing.Ward

/-! Averaging the positions of two external magnetic probes against
the original tests. The other reading is only required to be integrable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff


variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F G : Point 2 → Observable} {X : Observable} {f g : RealTest} {h : ℝ}

theorem integrate_one (hf : HasCompactSupport ⇑f) (hF : Continuous F.uncurry)
    (hX : Integrable X ν.toMeasure) :
    (∫ y, f y * ∫ σ, F y σ * X σ ∂ν.toMeasure) =
      ∫ σ, (∫ y, F y σ * f y) * X σ ∂ν.toMeasure := by
  let μ := (volume : Measure (Point 2)).restrict (tsupport ⇑f)
  have : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact hf.isCompact.measure_lt_top⟩
  let Y (y : Point 2) (σ : SpinConfiguration 2) := F y σ * f y * X σ
  have hi : Integrable Y.uncurry (μ.prod ν.toMeasure) := by
    let B (p : Point 2 × SpinConfiguration 2) := F p.1 p.2 * f p.1
    have hb : Continuous B := hF.mul (f.continuous.comp continuous_fst)
    obtain ⟨D, hD⟩ := (hf.isCompact.prod isCompact_univ).exists_bound_of_continuousOn hb.continuousOn
    refine (hX.comp_snd μ).bdd_mul hb.aestronglyMeasurable (c := D) ?_
    have ht : ∀ᵐ y ∂μ, y ∈ tsupport ⇑f := ae_restrict_mem (isClosed_tsupport _).measurableSet
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := ν.toMeasure)).ae ht]
      with p hp
    exact hD p ⟨hp, Set.mem_univ _⟩
  calc
    _ = ∫ y, ∫ σ, Y y σ ∂ν.toMeasure ∂μ := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport ⇑f)
        (fun _ hy => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hy) _)]
      apply integral_congr_ae
      filter_upwards with y
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with σ
      unfold Y
      ring
    _ = ∫ σ, ∫ y, Y y σ ∂μ ∂ν.toMeasure := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with σ
      unfold Y μ
      rw [integral_mul_const, setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun _ hy => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hy))]

theorem weighted_continuous (hg : HasCompactSupport ⇑g) (hG : Continuous G.uncurry) :
    Continuous (fun σ => ∫ y, G y σ * g y) := by
  have hc : Continuous (fun p : SpinConfiguration 2 × Point 2 => G p.2 p.1 * g p.2) :=
    (hG.comp continuous_swap).mul (g.continuous.comp continuous_snd)
  exact continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (f := fun σ y => G y σ * g y) hg.isCompact hc.continuousOn
    fun _ _ _ hy => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hy))

private theorem product_integrable {Y : Observable} (hY : Continuous Y)
    (hX : Integrable X ν.toMeasure) :
    Integrable (fun σ => Y σ * X σ) ν.toMeasure := by
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hY.continuousOn
  exact hX.bdd_mul hY.aestronglyMeasurable
    (c := D) (.of_forall fun σ => hD σ (Set.mem_univ _))

/-- Integration against the original left and right tests. -/
def average (f g : RealTest) (D : Point 2 → Point 2 → ℝ) : ℝ :=
  ∫ x, f x * ∫ y, g y * D x y

theorem integrate_two (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (hF : Continuous F.uncurry) (hG : Continuous G.uncurry) (hX : Integrable X ν.toMeasure) :
    average f g (fun x y => ∫ σ, X σ * (F x σ * G y σ) ∂ν.toMeasure) =
      ∫ σ, X σ * ((∫ x, F x σ * f x) * (∫ y, G y σ * g y)) ∂ν.toMeasure := by
  let Y (σ : SpinConfiguration 2) := ∫ y, G y σ * g y
  have hy : Continuous Y := weighted_continuous hg hG
  have hs (x : Point 2) :
      (∫ y, g y * ∫ σ, X σ * (F x σ * G y σ) ∂ν.toMeasure) =
        ∫ σ, F x σ * (Y σ * X σ) ∂ν.toMeasure := by
    have hx : Continuous (F x) := hF.comp (continuous_const.prodMk continuous_id)
    have h := integrate_one hg hG (product_integrable hx hX)
    simp only [mul_comm, mul_assoc, mul_left_comm, Y] at h ⊢
    exact h
  unfold average
  simp_rw [hs]
  rw [integrate_one hf hF (product_integrable hy hX)]
  exact integral_congr_ae (.of_forall fun σ => by dsimp only [Y]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
