module

public import ONModel3D.StatisticalMechanics.CenterKernel.Test
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-! The posterior identity on measurable events, center-kernel/latent.md,
lines 3–27 and center-kernel/rigid.md, lines 39–51. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open MeasureTheory Filter

variable {N : ℕ+} {D : Finset Site} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    {r : SpinConfiguration N → ℝ}

theorem Posterior.event (h : Posterior D μ ν r) (E : Set (Pattern N D)) (he : MeasurableSet E) :
    (μ.toMeasure.map (read D)).real E - (ν.toMeasure.map (read D)).real E =
      ∫ σ in (read D) ⁻¹' E, r σ ∂mass μ ν := by
  let w (σ : SpinConfiguration N) := 1 + r σ
  have hw : Continuous w := continuous_const.add h.continuous
  have hn (σ : SpinConfiguration N) : 0 ≤ w σ := by
    exact neg_le_iff_add_nonneg.mp ((neg_le_abs _).trans (h.bound σ))
  let ρ := (mass μ ν).withDensity fun σ => ENNReal.ofReal (w σ)
  have : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_ofReal
    (hw.integrable_of_hasCompactSupport (.of_compactSpace _)).hasFiniteIntegral
  have hd := continuous_read (N := N) D
  have hm : ρ.map (read D) = (μ.toMeasure + μ.toMeasure).map (read D) := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro F
    have hc := F.continuous.comp hd
    have hi (ξ : Measure (SpinConfiguration N)) [IsFiniteMeasure ξ] :
        Integrable (fun σ => F (read D σ)) ξ :=
      hc.integrable_of_hasCompactSupport (.of_compactSpace _)
    have ht := h.test (fun σ => F (read D σ)) hc
      (fun _ _ e => congrArg F (funext fun i => e i.val i.property))
    unfold ρ
    rw [integral_map hd.measurable.aemeasurable F.continuous.aestronglyMeasurable,
      integral_map hd.measurable.aemeasurable F.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]
    simp only [w, add_mul, one_mul, mul_comm (r _)]
    have hir : Integrable (fun σ => F (read D σ) * r σ) (mass μ ν) :=
      (hc.mul h.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_add (hi _) hir, ← ht, mass, integral_add_measure (hi _) (hi _),
      integral_add_measure (hi _) (hi _)]
    linarith
  have ht := congrArg (fun ξ : Measure (Pattern N D) => ξ.real E) hm
  simp only [map_measureReal_apply hd.measurable he] at ht ⊢
  rw [measureReal_add_apply] at ht
  have hr : Integrable r (mass μ ν) :=
    h.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hwE : ρ.real (read D ⁻¹' E) = ∫ σ in read D ⁻¹' E, w σ ∂mass μ ν := by
    unfold ρ
    rw [Measure.real, withDensity_apply _ (hd.measurable he),
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hw.aestronglyMeasurable]
  rw [hwE] at ht
  unfold w at ht
  rw [integral_add (integrable_const _) hr.integrableOn, setIntegral_const, smul_eq_mul,
    mul_one, mass, measureReal_add_apply] at ht
  unfold mass
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
