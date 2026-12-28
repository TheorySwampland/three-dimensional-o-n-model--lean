module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Central
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Finite-volume tilts and the normalization ratio for restoring
an arbitrary middle coupling while both end cuts are kept fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete

open MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (betaChi_pos)
open Ring.Lattice (band graph state shift continuous_shift)
open Ring.Endpoint (spin angles continuous_spin)

variable {Λ : Finset Site} {K R : ℕ} {b : ℝ}

theorem region_integral (Λ : Finset Site) (K R : ℕ) (hb : 0 ≤ b)
    {F : SpinConfiguration 2 → ℝ} (hf : Continuous F) :
    (∫ σ, F σ ∂(region Λ K R hb).toMeasure) =
      ∫ z, F (spin Λ z) ∂(angles (graph Λ K R hb)).toMeasure :=
  integral_map (continuous_spin Λ).measurable.aemeasurable hf.aestronglyMeasurable

theorem region_free_tilt (hΛ : band K R ⊆ Λ) (hb : 0 ≤ b) :
    (region Λ K R hb).toMeasure =
      (XY.freeLaw betaChi Λ).toMeasure.tilted (shift K R b) := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  rw [region_integral _ _ _ hb F.continuous, Ring.Lattice.finite_average hΛ hb F.continuous,
    integral_tilted, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  rw [smul_eq_mul, div_mul_eq_mul_div, mul_comm]

theorem region_critical (hΛ : band K R ⊆ Λ) :
    (region Λ K R betaChi_pos.le).toMeasure = (XY.freeLaw betaChi Λ).toMeasure := by
  rw [region_free_tilt hΛ betaChi_pos.le,
    show shift K R betaChi = 0 by funext σ; simp [shift], tilted_zero]

theorem region_tilt (hΛ : band K R ⊆ Λ) (hb : 0 ≤ b) :
    (region Λ K R hb).toMeasure =
      (region Λ K R betaChi_pos.le).toMeasure.tilted (shift K R b) := by
  rw [region_critical hΛ, region_free_tilt hΛ hb]

private theorem inverse_weight (μ : ProbabilityMeasure (SpinConfiguration 2)) (K R : ℕ) (b : ℝ) :
    (∫ σ, Real.exp (-(shift K R b σ)) ∂μ.toMeasure.tilted (shift K R b)) =
      1 / ∫ σ, Real.exp (shift K R b σ) ∂μ.toMeasure := by
  simpa using! (integral_exp_tilted (μ := μ.toMeasure) (shift K R b) (-(shift K R b)))

private theorem partition_pos (μ : ProbabilityMeasure (SpinConfiguration 2)) (K R : ℕ) (b : ℝ) :
    0 < ∫ σ, Real.exp (shift K R b σ) ∂μ.toMeasure :=
  integral_exp_pos ((continuous_shift K R b).rexp.integrable_of_hasCompactSupport
    (.of_compactSpace _))

/-- Testing an inverse tilt in the heated graph suffices to compare the
normalizations. The conditional comparison is needed only in the band. -/
theorem partition_of_inverse (hΛ : band K R ⊆ Λ) (hb : 0 ≤ b) {D : ℝ}
    (h : (∫ σ, Real.exp (-(shift K R b σ)) ∂(state K R b).toMeasure) ≤
      D * ∫ σ, Real.exp (-(shift K R b σ)) ∂(region Λ K R hb).toMeasure) :
    (∫ σ, Real.exp (shift K R b σ) ∂(region Λ K R betaChi_pos.le).toMeasure) ≤
      D * ∫ σ, Real.exp (shift K R b σ) ∂(XY.freeState betaChi).toMeasure := by
  rw [region_tilt hΛ hb, state, ProbabilityMeasure.coe_mk, inverse_weight, inverse_weight,
    ← mul_div_assoc, mul_one, div_le_div_iff₀ (partition_pos _ _ _ _) (partition_pos _ _ _ _),
    one_mul] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete
