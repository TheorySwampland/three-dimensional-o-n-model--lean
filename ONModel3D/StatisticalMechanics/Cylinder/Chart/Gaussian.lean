module

public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Density
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Polar
import Mathlib.Tactic

/-! Gaussian integration on the transverse field, including exact normalization on measurable subsets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart

open MeasureTheory Set Filter Rotor
open scoped Pointwise ENNReal Topology

variable {N L : ℕ+}

open ProbabilityTheory FixedCenter.Large.Radial

variable {ρ : ℝ} {r : ℕ}

theorem law_withDensity (N : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) :
    law N r ρ = volume.withDensity (fun a : Field N =>
      ∏ i, gaussianPDF 0 ((r:ℝ) / ρ).toNNReal (a i)) := by
  let v := ((r:ℝ) / ρ).toNNReal
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr (by positivity : 0 < (r:ℝ) / ρ)).ne'
  have hm : ∀ _ : Axis N, SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 v)) :=
    fun _ => by rw [← gaussianReal_of_var_ne_zero _ hv]; infer_instance
  unfold law
  change (Measure.pi fun _ : Axis N => gaussianReal 0 v) = _
  simp only [gaussianReal_of_var_ne_zero _ hv]
  exact @Stiffness.Predict.pi_withDensity (Axis N) _ (fun _ => ℝ) _
    (fun _ => volume) _ (fun _ => gaussianPDF 0 v) (fun _ => measurable_gaussianPDF _ _) hm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem setIntegral_law (hρ : 0 < ρ) (hr : 0 < r) {A : Set (Field N)} (ha : MeasurableSet A)
    (G : Field N → E) :
    (∫ a in A, G a ∂law N r ρ) = multiplier N ρ r • ∫ a in A, profile ρ r a • G a := by
  have hm : Measurable (fun a : Field N => ∏ i, gaussianPDF 0 ((r:ℝ) / ρ).toNNReal (a i)) :=
    Finset.measurable_prod _ fun i _ => (measurable_gaussianPDF _ _).comp (measurable_pi_apply i)
  rw [law_withDensity N hρ hr, restrict_withDensity ha,
    integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.prod_lt_top fun _ _ => gaussianPDF_lt_top),
    ← integral_smul]
  simp only [ENNReal.toReal_prod, toReal_gaussianPDF, product_density hρ hr, mul_smul]

theorem integral_law (hρ : 0 < ρ) (hr : 0 < r) (G : Field N → E) :
    (∫ a, G a ∂law N r ρ) = multiplier N ρ r • ∫ a, profile ρ r a • G a := by
  simpa using setIntegral_law hρ hr MeasurableSet.univ G

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart
end
