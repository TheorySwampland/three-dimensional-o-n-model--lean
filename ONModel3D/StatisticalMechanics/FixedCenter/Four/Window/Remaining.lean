module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Window.Integrable

/-! Integrating all unspecified local samples leaves the insertion on
the selected edge, weighted by the product of the other original bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window

open MeasureTheory Finset Four.Stream LeeYang Moderate
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {β s Δ a B : ℝ}

variable (G : Graph N V E) (e : E)
variable {t : E → ℝ} {L : Arm → ℝ} {H : Sample m → ℝ}
variable [Fintype V] [Fintype E] [DecidableEq E]

def coefficient (t : E → ℝ) (σ : V → Spin N) :=
  (Fill.spinWeight G σ : ℂ) * ∏ f ∈ univ.erase e, original G f (t f) σ

def remaining (t : E → ℝ) (L : Arm → ℝ) (H : Sample m → ℝ) (s : ℝ)
    (p : (V → Spin N) × Sample m) :=
  coefficient G e t p.1 * tagged G e t L H s p.1 p.2

theorem collapse (hΔ : 0 < Δ) (ht : ∀ f, |t f| ≤ 1) (L : Arm → ℝ) (H : Sample m → ℝ)
    (hb : Integrable (bound G.β) (law G.β m Δ)) (σ : V → Spin N) :
    (∫ x, table G e t L H (m * Δ) (σ,x) ∂samples E G.β m Δ) =
      ∫ x, remaining G e t L H (m * Δ) (σ,x) ∂law G.β m Δ := by
  have he :
      (∏ f ∈ univ.erase e, ∫ x, unrolled G e t L H (m * Δ) σ f x ∂law G.β m Δ) =
        ∏ f ∈ univ.erase e, original G f (t f) σ := by
    refine prod_congr rfl fun f hf => ?_
    simp only [unrolled, ite_eq_right (ne_of_mem_erase hf)]
    exact integral_packet G f hΔ (ht f) hb σ
  have hj : unrolled G e t L H (m * Δ) σ e = tagged G e t L H (m * Δ) σ := by
    ext x
    rw [unrolled, ite_eq_left rfl]
  simp only [table, samples, remaining, coefficient]
  rw [integral_const_mul, integral_fintype_prod_eq_prod (unrolled G e t L H (m * Δ) σ),
    ← prod_erase_mul _ _ (mem_univ e), he, hj, integral_const_mul, mul_assoc]

theorem continuous_coefficient (t : E → ℝ) : Continuous (coefficient G e t) :=
  (Complex.continuous_ofReal.comp (continuous_spinWeight G)).mul
    (continuous_finsetProd _ fun _ _ => continuous_original _ _ _)

theorem measurable_remaining (t : E → ℝ) (L : Arm → ℝ) (s : ℝ) (hH : Measurable H) :
    Measurable (remaining G e t L H s) :=
  ((continuous_coefficient G e t).measurable.comp measurable_fst).mul
    ((continuous_packet G e s (t e) L m).measurable.mul
      (Complex.continuous_ofReal.measurable.comp (hH.comp measurable_snd)))

theorem integrable_remaining (hs : 0 ≤ s) (ht : ∀ f, |t f| ≤ 1)
    (hL : ∀ i, L i ∈ Set.Icc 1 (Real.exp 1)) (hH : Measurable H) (hp : ∀ x, 0 ≤ H x)
    (hi : Integrable (fun x => bound G.β x * H x) (law G.β m Δ)) :
    Integrable (remaining G e t L H s) ((prior V N).prod (law G.β m Δ)) := by
  have hσ : Integrable (fun σ => ‖coefficient G e t σ‖) (prior V N) :=
    (continuous_coefficient G e t).norm.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (hσ.mul_prod hi).mono' (measurable_remaining G e t L _ hH).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [remaining, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_tagged G e hs ht hL hp _ _) (norm_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window
end
