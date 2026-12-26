module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Window.Spin

/-! The single-edge change of variables and the resulting comparison
with the free Gaussian law. The integrability assumption involves only
the chosen local sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window

open MeasureTheory Finset Four.Stream LeeYang Moderate
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {β s Δ a B : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) {t : E → ℝ} {L : Arm → ℝ}
  {H : Sample m → ℝ}

theorem reduce [DecidableEq E] (ht : ∀ f, |t f| ≤ 1) (e : E)
    (hL : ∀ i, L i ∈ Set.Icc 1 (Real.exp 1))
    (hΔ : 0 < Δ) (hb : Integrable (bound G.β) (law G.β m Δ))
    (hH : Measurable H) (hp : ∀ x, 0 ≤ H x)
    (hi : Integrable (fun x => bound G.β x * H x) (law G.β m Δ)) :
    Integrable (fun ω => test G e t L H (G.path Δ ω)) (G.law m Δ) ∧
    (∫ ω, test G e t L H (G.path Δ ω) ∂G.law m Δ) =
      ∫ σ, ∫ x, remaining G e t L H (m * Δ) (σ,x) ∂law G.β m Δ ∂prior V N := by
  have hm := measurable_test G e t L hH
  have h := integrable_table G e hΔ ht hL hb hH hp hi
  rw [integrable_pack G hΔ hm, integral_pack G hΔ hm,
    ← show table G e t L H (m * Δ) = _ from funext (table_eq G e t L H (m * Δ))]
  exact ⟨h, (integral_prod _ h).trans
    (integral_congr_ae (ae_of_all _ (collapse G e hΔ ht L H hb)))⟩

theorem expose (ht : ∀ f, |t f| ≤ 1) (e : E)
    (hL : ∀ i, L i ∈ Set.Icc 1 (Real.exp 1))
    (hΔ : 0 < Δ) (hb : Integrable (bound G.β) (law G.β m Δ))
    (hH : Measurable H) (hp : ∀ x, 0 ≤ H x)
    (hi : Integrable (fun x => bound G.β x * H x) (law G.β m Δ)) :
    (∫ ω, weight G t e L (G.path Δ ω) * (H (read e (G.path Δ ω)) : ℂ) ∂G.law m Δ) =
      ∫ x, (∫ σ, observable G e t L (m * Δ) x σ ∂prior V N) *
        ((H x / LeeYang.partition G.H : ℝ) : ℂ) ∂law G.β m Δ := by
  classical
  refine (reduce G ht e hL hΔ hb hH hp hi).2.trans ?_
  rw [integral_integral_swap (f := fun σ x => remaining G e t L H (m * Δ) (σ,x))
    (integrable_remaining G e (by positivity) ht hL hH hp hi)]
  simp only [remaining_eq, integral_mul_const]

theorem estimate {t : E → ℝ} (ht : ∀ f, |t f| ≤ 1) (e : E)
    {L : Arm → ℝ} (hL : ∀ i, L i ∈ Set.Icc 1 (Real.exp 1))
    (hΔ : 0 < Δ) (hb : Integrable (bound G.β) (law G.β m Δ))
    (hins : Trace.Inserts (G.u e) (G.v e)
      (fun σ => Tilted.bias G t σ * (Real.exp (G.H σ) : ℂ)) (LeeYang.partition G.H * B))
    {H : Sample m → ℝ} (hH : Measurable H) (hp : ∀ x, 0 ≤ H x)
    (hi : Integrable (fun x => bound G.β x * H x) (law G.β m Δ)) :
    Integrable (fun ω => weight G t e L (G.path Δ ω) *
      (H (read e (G.path Δ ω)) : ℂ)) (G.law m Δ) ∧
    ‖∫ ω, weight G t e L (G.path Δ ω) * (H (read e (G.path Δ ω)) : ℂ) ∂G.law m Δ‖ ≤
      B * ∫ x, bound G.β x * H x ∂law G.β m Δ := by
  classical
  obtain ⟨hi', he⟩ := reduce G ht e hL hΔ hb hH hp hi
  exact ⟨hi', (congrArg norm he).trans_le
    (average G e (by positivity) ht hL hins hH hp hi)⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window
end
