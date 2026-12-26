module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Window.Blank

/-! Integrate against the independent array of local samples, with the
physical density attached to the integrand. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window

open MeasureTheory Finset Four.Stream LeeYang Moderate
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {β s Δ a B : ℝ}

variable (G : Graph N V E) [Fintype E] [Fintype V]

theorem density_pack (s : ℝ) (p : (V → Spin N) × (E → Sample m)) :
    density G s (pack p) = Fill.spinWeight G p.1 * ∏ e, change G e s (p.2 e) p.1 := by
  simp only [density, Fill.density, endpoint, change, pack, group, Fintype.prod_prod_type,
    prod_mul_distrib, site, Graph.drift, mul_assoc]

theorem integrable_pack (hΔ : 0 < Δ) {F : Path N V E m → ℂ} (hF : Measurable F) :
    Integrable (fun ω => F (G.path Δ ω)) (G.law m Δ) ↔
      Integrable (fun p => (density G (m * Δ) (pack p) : ℂ) * F (pack p)) (reference G m Δ) := by
  have hp := pack_preserving G m Δ
  have hd := continuous_density G m (m * Δ)
  have hm : Measurable (fun z : Path N V E m => (density G (m * Δ) z : ℂ) * F z) :=
    (Complex.continuous_ofReal.comp hd).measurable.mul hF
  rw [Convert.integrable_weight (path_preserving G m hΔ) hd.measurable
    (density_pos G _) hF.aestronglyMeasurable]
  simp only [Complex.real_smul]
  exact (hp.integrable_comp hm.aestronglyMeasurable).symm

theorem integral_pack (hΔ : 0 < Δ) {F : Path N V E m → ℂ} (hF : Measurable F) :
    (∫ ω, F (G.path Δ ω) ∂G.law m Δ) =
      ∫ p, (density G (m * Δ) (pack p) : ℂ) * F (pack p) ∂reference G m Δ := by
  have hd := continuous_density G m (m * Δ)
  have hm : Measurable (fun z : Path N V E m => (density G (m * Δ) z : ℂ) * F z) :=
    (Complex.continuous_ofReal.comp hd).measurable.mul hF
  rw [Convert.integral_weight (path_preserving G m hΔ) hd.measurable
    (density_pos G _) hF.aestronglyMeasurable]
  simp only [Complex.real_smul]
  exact (Endpoint.pull (pack_preserving G m Δ) hm).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window
end
