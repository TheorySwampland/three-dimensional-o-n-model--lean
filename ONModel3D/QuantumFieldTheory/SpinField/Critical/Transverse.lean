module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Pressure

/-! Reduction of a one-axis pressure bound to the entrywise comparison
of longitudinal and transverse correlations in a nonnegative axial field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory ProbabilityTheory Filter StatisticalMechanics.PhaseDiagram
open scoped Topology ProbabilityTheory

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

def spinCoord (i : Fin N) (x : Site) (σ : SpinConfiguration N) : ℝ := (σ x).val i

theorem continuous_spinCoord (i : Fin N) (x : Site) : Continuous (spinCoord i x) :=
  (EuclideanSpace.proj i).continuous.comp (continuous_spin N x)

/-- It suffices to compare entries on the support of a single nonnegative
source. Both expectations are computed in the same tilted law. -/
def HasTransverseComparison (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ i : Fin N, ∃ j : Fin N, i ≠ j ∧
    ∀ (S : Finset Site) (c : Site → ℝ), (∀ x ∈ S, 0 ≤ c x) →
    ∀ t : ℝ, 0 < t →
      let ρ := ν.toMeasure.tilted (fun σ => t * weightedSpin S c σ i)
      ∀ x ∈ S, ∀ y ∈ S, cov[spinCoord i x, spinCoord i y; ρ] ≤
        ∫ σ, spinCoord j x σ * spinCoord j y σ ∂ρ

/-- Sum a pointwise comparison with nonnegative coefficients in the
same finite set. No separate sign assumption on the covariances is used. -/
theorem weighted_variance_le {ρ : Measure (SpinConfiguration N)} [IsFiniteMeasure ρ]
    (S : Finset Site) {c : Site → ℝ} (hc : ∀ x ∈ S, 0 ≤ c x)
    (h : ∀ x ∈ S, ∀ y ∈ S, cov[spinCoord i x, spinCoord i y; ρ] ≤
      ∫ σ, spinCoord j x σ * spinCoord j y σ ∂ρ) :
    Var[fun σ => weightedSpin S c σ i; ρ] ≤ ∫ σ, (weightedSpin S c σ j)^2 ∂ρ := by
  let A (d : Fin N) (x : ↥S) (σ : SpinConfiguration N) := c x.val * spinCoord d x.val σ
  have ha (d : Fin N) (x : ↥S) : Continuous (A d x) :=
    continuous_const.mul (continuous_spinCoord d x.val)
  have hi (x : ↥S) : MemLp (A i x) 2 ρ :=
    (ha i x).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hj (x y : ↥S) : Integrable (fun σ => A j x σ * A j y σ) ρ :=
    ((ha j x).mul (ha j y)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (d : Fin N) : (fun σ => weightedSpin S c σ d) = ∑ x, A d x := by
    funext σ
    rw [Finset.sum_apply, weightedSpin_apply]
    exact (Finset.sum_coe_sort S (fun x => c x * (σ x).val d)).symm
  have hs (σ) : (weightedSpin S c σ j)^2 = ∑ x, ∑ y, A j x σ * A j y σ := by
    have hσ : weightedSpin S c σ j = ∑ x, A j x σ :=
      (congrFun (he j) σ).trans (Finset.sum_apply σ _ _)
    rw [hσ, sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [he i, variance_sum hi]
  simp_rw [hs]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hj x y))]
  apply Finset.sum_le_sum
  intro x _
  rw [integral_finsetSum _ (fun y _ => hj x y)]
  apply Finset.sum_le_sum
  intro y _
  unfold A
  rw [covariance_const_mul_left, covariance_const_mul_right, ← mul_assoc]
  have hh := mul_le_mul_of_nonneg_left (h x x.property y y.property)
    (mul_nonneg (hc _ x.property) (hc _ y.property))
  refine hh.trans_eq ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with σ
  ring

/-- The Ward identity in the normalized tilted measure. -/
theorem IsSpinSymmetric.ward_tilted (hs : IsSpinSymmetric ν) (hij : i ≠ j)
    (S : Finset Site) (c : Site → ℝ) (t : ℝ) :
    let ρ := ν.toMeasure.tilted (fun σ => t * weightedSpin S c σ i)
    (∫ σ, weightedSpin S c σ i ∂ρ) = (∫ σ, (weightedSpin S c σ j)^2 ∂ρ) * t := by
  let X (σ : SpinConfiguration N) := weightedSpin S c σ i
  have he (Z : SpinConfiguration N → ℝ) :
      (∫ σ, Z σ ∂ν.toMeasure.tilted (fun σ => t * X σ)) =
        (∫ σ, Z σ * Real.exp (t * X σ) ∂ν.toMeasure) / mgf X ν.toMeasure t := by
    rw [integral_tilted_mul_eq_mgf, ← integral_div]
    apply integral_congr_ae
    filter_upwards with σ
    rw [smul_eq_mul]
    ring
  dsimp only
  rw [he, he]
  unfold X
  rw [hs.ward hij]
  ring

theorem HasTransverseComparison.exp_le (h : HasTransverseComparison ν)
    (hs : IsSpinSymmetric ν) (ht : IsTranslationInvariant ν)
    (i : Fin N) (S : Finset Site) (c : Site → ℝ) (hc : ∀ x ∈ S, 0 ≤ c x) :
    (∫ σ, Real.exp (weightedSpin S c σ i) ∂ν.toMeasure) ≤
      Real.exp (spinForm ν S c / (2 * (N : ℝ))) := by
  obtain ⟨j,hij,hc'⟩ := h i
  have h0 : (∫ σ, weightedSpin S c σ i ∂ν.toMeasure) = 0 := by
    simpa only [zero_mul, Real.exp_zero, mul_one] using hs.ward hij S c 0
  rw [mul_comm (2 : ℝ) (N : ℝ), ← div_div, ← hs.integral_weightedSpin_sq ht S c i]
  apply integral_exp_le_of_slope ν (continuous_weightedSpin_apply N S c i) h0
  intro t hp
  have hh : IsProbabilityMeasure (ν.toMeasure.tilted (fun σ => t * weightedSpin S c σ i)) :=
    isProbabilityMeasure_tilted
      ((continuous_const.mul (continuous_weightedSpin_apply N S c i)).rexp.integrable_of_hasCompactSupport
        (.of_compactSpace _))
  exact (mul_le_mul_of_nonneg_right (weighted_variance_le S hc (hc' S c hc t hp)) hp.le).trans_eq
    (hs.ward_tilted hij S c t).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
