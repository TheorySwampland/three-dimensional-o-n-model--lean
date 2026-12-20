module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Fourth
public import Mathlib.Probability.Moments.Covariance
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Blue

/-! The Ginibre comparison for two real charge observables, first in
an aligned finite volume and then in the plus state. Both characters
may read the same site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY

open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

variable {S Λ : Finset Site} {β : ℝ}

theorem charge_covariance_eq (μ : ProbabilityMeasure (SpinConfiguration 2))
    (p q : Charge ↥S) :
    covariance (fun σ => (character p σ).re) (fun σ => (character q σ).re) μ.toMeasure =
      ((moment μ (p*q)).re + (moment μ (p/q)).re) / 2 -
        (moment μ p).re * (moment μ q).re := by
  have hc (r : Charge ↥S) : Continuous fun σ => (character r σ).re :=
    Complex.continuous_re.comp (continuous_character r)
  have hi (r : Charge ↥S) : Integrable (fun σ => (character r σ).re) μ.toMeasure :=
    (hc r).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm (r : Charge ↥S) : (∫ σ, (character r σ).re ∂μ.toMeasure) = (moment μ r).re :=
    integral_re ((continuous_character r).integrable_of_hasCompactSupport (.of_compactSpace _))
  have he (σ : SpinConfiguration 2) :
      (character p σ).re * (character q σ).re =
        ((character (p*q) σ).re + (character (p/q) σ).re) / 2 := by
    let z (i : ↥S) := point (σ i.val)
    change re (p z) * re (q z) = (re (p z * q z) + re (p z / q z)) / 2
    rw [real_mul,real_div]
    ring
  rw [covariance_eq_sub ((hc p).memLp_of_hasCompactSupport (.of_compactSpace _))
    ((hc q).memLp_of_hasCompactSupport (.of_compactSpace _))]
  simp only [Pi.mul_apply,he,integral_div,integral_add (hi _) (hi _),hm]

theorem plusLaw_charge_covariance_nonneg (hβ : 0 ≤ β) (h : S ⊆ Λ) (p q : Charge ↥S) :
    0 ≤ covariance (fun σ => (character p σ).re) (fun σ => (character q σ).re)
      (plusLaw β Λ).toMeasure := by
  have hp := Current.fourier_product_lower (bondCharge Λ) (A := fun _ => β) (fun _ => hβ)
    (extendCharge h p) (extendCharge h q)
  rw [Current.fourier_product,mul_comm] at hp
  rw [charge_covariance_eq,sub_nonneg]
  simp only [plusLaw_moment β h]
  exact hp

theorem plusState_charge_covariance_nonneg (hβ : 0 ≤ β) (p q : Charge ↥S) :
    0 ≤ covariance (fun σ => (character p σ).re) (fun σ => (character q σ).re)
      (plusState β).toMeasure := by
  have hc : Continuous (fun μ : ProbabilityMeasure (SpinConfiguration 2) =>
      covariance (fun σ => (character p σ).re) (fun σ => (character q σ).re) μ.toMeasure) := by
    simp only [charge_covariance_eq]
    exact (((continuous_moment_re (p*q)).add (continuous_moment_re (p/q))).div_const 2).sub
      ((continuous_moment_re p).mul (continuous_moment_re q))
  exact (isClosed_le continuous_const hc).mem_of_tendsto (tendsto_plusLaw hβ eventually_subset_box)
    ((eventually_subset_box S).mono fun _ h => plusLaw_charge_covariance_nonneg hβ h p q)

theorem plusState_axis_covariance_nonneg (hβ : 0 ≤ β) (x y : Site) :
    0 ≤ covariance (fun σ : SpinConfiguration 2 => ⟪axis.val,(σ x).val⟫_ℝ)
      (fun σ => ⟪axis.val,(σ y).val⟫_ℝ) (plusState β).toMeasure := by
  let s : Finset Site := {x,y}
  have he (z : ↥s) : (fun σ => (character (evaluation z) σ).re) =
      fun σ : SpinConfiguration 2 => ⟪axis.val,(σ z.val).val⟫_ℝ := by
    funext σ
    change re (point (σ z.val)) = _
    rw [real_inner_comm,inner_eq,point_axis,div_one]
  have h := plusState_charge_covariance_nonneg hβ (evaluation (⟨x,by simp [s]⟩ : ↥s))
    (evaluation (⟨y,by simp [s]⟩ : ↥s))
  rwa [he,he] at h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY
end
