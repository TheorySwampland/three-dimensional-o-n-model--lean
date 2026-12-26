module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Window.Estimate

/-! Bounded and constant tests, including the insertion at a single
specified terminal coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window

open MeasureTheory Finset Four.Stream LeeYang Moderate
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {β s Δ a B : ℝ}

theorem scale_mem (i : Arm) {r : ℝ} (hr : r ∈ Set.Icc 1 (Real.exp 1)) :
    ∀ k, scale i r k ∈ Set.Icc 1 (Real.exp 1) := by
  intro k
  unfold scale
  split
  · exact hr
  exact unit_scale k

theorem extra_scale (G : Graph N V E) (t : E → ℝ) (e : E) (i : Arm) (r : ℝ)
    (z : Path N V E m) :
    extra G t e (scale i r) z =
      Complex.exp (((r-1 : ℝ) : ℂ) * coupling G (t e) (read e z) i
        (z.1.1 (Leaf.corner G.u G.v (e,i.1)))) := by
  rw [extra, prod_eq_single_of_mem i (mem_univ _)]
  · simp [scale]
  · intro j _ hj
    simp [scale, hj]

variable [Fintype V] [Fintype E] (G : Graph N V E)

omit [Fintype V] in
theorem weight_one (t : E → ℝ) (e : E) (z : Path N V E m) :
    weight G t e 1 z = G.boost t z := by
  simp [weight, extra]

theorem estimate_bounded {K : ℝ} {t : E → ℝ} (ht : ∀ f, |t f| ≤ 1) (e : E)
    {L : Arm → ℝ} (hL : ∀ i, L i ∈ Set.Icc 1 (Real.exp 1))
    (hΔ : 0 < Δ) (hb : Integrable (bound G.β) (law G.β m Δ))
    (hins : Trace.Inserts (G.u e) (G.v e)
      (fun σ => Tilted.bias G t σ * (Real.exp (G.H σ) : ℂ)) (LeeYang.partition G.H * B))
    {H : Sample m → ℝ} (hH : Measurable H) (hp : ∀ x, 0 ≤ H x)
    (hK : ∀ x, H x ≤ K) :
    Integrable (fun ω => weight G t e L (G.path Δ ω) *
      (H (read e (G.path Δ ω)) : ℂ)) (G.law m Δ) ∧
    ‖∫ ω, weight G t e L (G.path Δ ω) * (H (read e (G.path Δ ω)) : ℂ) ∂G.law m Δ‖ ≤
      B * ∫ x, bound G.β x * H x ∂law G.β m Δ := by
  apply estimate G ht e hL hΔ hb hins hH hp
  exact hb.mul_bdd (c := K) hH.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (hp x)]
    exact hK x)

theorem estimate_one {t : E → ℝ} (ht : ∀ f, |t f| ≤ 1) (e : E)
    {L : Arm → ℝ} (hL : ∀ i, L i ∈ Set.Icc 1 (Real.exp 1))
    (hΔ : 0 < Δ) (hb : Integrable (bound G.β) (law G.β m Δ))
    (hins : Trace.Inserts (G.u e) (G.v e)
      (fun σ => Tilted.bias G t σ * (Real.exp (G.H σ) : ℂ)) (LeeYang.partition G.H * B)) :
    Integrable (fun ω => weight G t e L (G.path Δ ω)) (G.law m Δ) ∧
    ‖∫ ω, weight G t e L (G.path Δ ω) ∂G.law m Δ‖ ≤
      B * ∫ x, bound G.β x ∂law G.β m Δ := by
  simpa only [Complex.ofReal_one, mul_one] using
    estimate_bounded G ht e hL hΔ hb hins (measurable_const (a := (1:ℝ)))
      (fun _ => zero_le_one) (K := 1) (fun _ => le_rfl)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window
end
