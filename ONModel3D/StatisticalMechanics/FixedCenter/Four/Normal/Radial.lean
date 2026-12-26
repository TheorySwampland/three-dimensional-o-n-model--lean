module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.PlaneVolume
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The radial measure of the complex plane uses ordinary radius, with
the full factor 2πr included. The companion phase measure is a probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal

open MeasureTheory ProbabilityTheory PhaseDiagram
open scoped ComplexConjugate ENNReal NNReal

variable {v s β : ℝ}

open Set

instance : SigmaFinite radial := by
  unfold radial
  infer_instance

theorem radial_pos : ∀ᵐ r ∂radial, 0 < r := by
  have h : radial ≪ volume.restrict (Ioi (0:ℝ)) := withDensity_absolutelyContinuous _ _
  exact h.ae_le (ae_restrict_mem measurableSet_Ioi)

theorem area :
    (volume : Measure (SpinSpace 2)).toSphere univ = ENNReal.ofReal (2*Real.pi) := by
  rw [Measure.toSphere_apply_univ]
  change (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞) *
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = _
  rw [finrank_euclideanSpace, Fintype.card_fin, EuclideanSpace.volume_ball_fin_two,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem area_preserving :
    MeasurePreserving XY.point (volume : Measure (SpinSpace 2)).toSphere
      (ENNReal.ofReal (2 * Real.pi) • XY.uniform) := by
  have h := XY.point_preserving.smul_measure (ENNReal.ofReal (2 * Real.pi))
  rw [← area] at h ⊢
  let μ := (volume : Measure (SpinSpace 2)).toSphere
  have he : μ univ • sphereLaw 2 = μ := by
    change μ univ • (μ univ)⁻¹ • μ = μ
    rw [smul_smul, ENNReal.mul_inv_cancel
      (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)) (measure_ne_top _ _), one_smul]
  rwa [he] at h

theorem radius_preserving :
    MeasurePreserving (Subtype.val : Ioi (0:ℝ) → ℝ) (Measure.volumeIoiPow 1)
      ((volume.restrict (Ioi 0)).withDensity ENNReal.ofReal) := by
  have hp : MeasurePreserving (Subtype.val : Ioi (0:ℝ) → ℝ) (volume.comap Subtype.val)
      (volume.restrict (Ioi 0)) :=
    ⟨measurable_subtypeVal, map_comap_subtypeVal measurableSet_Ioi _⟩
  exact preserving_density hp measurable_id.ennreal_ofReal (fun r => by simp)

theorem radial_eq :
    radial = ENNReal.ofReal (2 * Real.pi) •
      (volume.restrict (Ioi (0 : ℝ))).withDensity ENNReal.ofReal := by
  rw [← withDensity_smul _ (f := ENNReal.ofReal) measurable_id.ennreal_ofReal, radial]
  congr 1
  funext x
  exact ENNReal.ofReal_mul (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal
end
