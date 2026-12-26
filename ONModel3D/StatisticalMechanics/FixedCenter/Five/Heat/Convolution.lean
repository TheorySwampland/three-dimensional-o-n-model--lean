module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Lattice
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Correlation

/-! The lattice inequality for two positive densities persists under convolution
with the same product Gaussian, by the four-functions inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set Transport

variable {ι : Type} [Fintype ι] {d : ι → ℝ} {μ ν : Measure (ι → ℝ)}
    {p q : (ι → ℝ) → ℝ}
local notation "E" => (ι → ℝ)

theorem integral_eq_density {K : Set E} (hK : MeasurableSet K)
    (hp : HasDensity K p μ) (f : E → ℝ) :
    (∫ x, f x ∂μ) = ∫ x in K, p x * f x := by
  rw [hp.eq, integral_withDensity_eq_integral_toReal_smul₀
    (hp.continuousOn.aemeasurable hK).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hK] with x hx
  rw [ENNReal.toReal_ofReal (hp.pos x hx).le, smul_eq_mul]

theorem density_eq_box (hp : HasDensity (Icc 0 d) p μ) (σ : ℝ) (z : E) :
    density μ id σ z = ∫ x in Icc 0 d, p x * pdf σ x z :=
  integral_eq_density measurableSet_Icc hp (fun x => pdf σ x z)

theorem cross_density (hd : ∀ i, 0 < d i) (hp : HasDensity (Icc 0 d) p μ)
    (hq : HasDensity (Icc 0 d) q ν) (h : Cross (Icc 0 d) p q) (σ : ℝ) :
    Cross Set.univ (density μ id σ) (density ν id σ) := by
  intro z _ w _
  have hc (v : E) : Continuous fun x => pdf σ x v := by
    have h' := (continuous_pdf (ι := ι) σ).comp (continuous_id.prodMk (continuous_const (y := v)))
    exact h'
  simp only [density_eq_box hp, density_eq_box hq]
  refine four_box hd
    (hp.continuousOn.mul (hc _).continuousOn)
    (hq.continuousOn.mul (hc _).continuousOn)
    (hp.continuousOn.mul (hc _).continuousOn)
    (hq.continuousOn.mul (hc _).continuousOn)
    (fun x hx => mul_nonneg (hp.pos x hx).le (pdf_nonneg _ _ _))
    (fun x hx => mul_nonneg (hq.pos x hx).le (pdf_nonneg _ _ _))
    (fun x hx => mul_nonneg (hp.pos x hx).le (pdf_nonneg _ _ _))
    (fun x hx => mul_nonneg (hq.pos x hx).le (pdf_nonneg _ _ _)) ?_
  intro x hx y hy
  conv_lhs => rw [mul_mul_mul_comm]
  conv_rhs => rw [mul_mul_mul_comm]
  exact mul_le_mul (h x hx y hy) (cross_pdf σ x y z w)
    (mul_nonneg (pdf_nonneg _ _ _) (pdf_nonneg _ _ _))
    ((mul_nonneg (hp.pos x hx).le (hq.pos y hy).le).trans (h x hx y hy))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
