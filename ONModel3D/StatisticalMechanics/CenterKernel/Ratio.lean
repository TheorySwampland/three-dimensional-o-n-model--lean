module

public import ONModel3D.StatisticalMechanics.CenterKernel.Test

/-! Identifying the signed posterior from two positive likelihoods
with a common factor, center-kernel/latent.md, lines 11–27. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open MeasureTheory

def signed (a b : ℝ) : ℝ := (a-b)/(a+b)

theorem signed_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : |signed a b| ≤ 1 := by
  rw [signed, abs_div, abs_of_pos (add_pos ha hb), div_le_one (add_pos ha hb)]
  simpa only [abs_of_pos ha, abs_of_pos hb] using abs_sub a b

theorem signed_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : signed a b * (a+b) = a-b :=
  div_mul_cancel₀ _ (add_pos ha hb).ne'

theorem continuous_signed {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hp : ∀ x, 0 < a x) (hq : ∀ x, 0 < b x) :
    Continuous (fun x => signed (a x) (b x)) :=
  (ha.sub hb).div (ha.add hb) fun x => (add_pos (hp x) (hq x)).ne'

variable {N : ℕ+} {D : Finset Site} {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)}

theorem signed_test {a b F : SpinConfiguration N → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hp : ∀ σ, 0 < a σ) (hq : ∀ σ, 0 < b σ)
    (hf : Continuous F)
    (hμ : ∀ G : SpinConfiguration N → ℝ, Continuous G → DependsOn G (D : Set Site) →
      (∫ σ, G σ ∂μ.toMeasure) = ∫ σ, G σ * F σ * a σ ∂ρ.toMeasure)
    (hν : ∀ G : SpinConfiguration N → ℝ, Continuous G → DependsOn G (D : Set Site) →
      (∫ σ, G σ ∂ν.toMeasure) = ∫ σ, G σ * F σ * b σ ∂ρ.toMeasure)
    (hd : DependsOn (fun σ => signed (a σ) (b σ)) (D : Set Site)) :
    Posterior D μ ν (fun σ => signed (a σ) (b σ)) := by
  have hs := continuous_signed ha hb hp hq
  refine ⟨hs, hd, fun σ => signed_bound (hp σ) (hq σ), ?_⟩
  intro G hg hgd
  let H (σ : SpinConfiguration N) := G σ * signed (a σ) (b σ)
  have hH : Continuous H := hg.mul hs
  have hdep : DependsOn H (D : Set Site) :=
    fun _ _ h => congrArg₂ (· * ·) (hgd h) (hd h)
  have hi {K : SpinConfiguration N → ℝ} (hc : Continuous K)
      (p : ProbabilityMeasure (SpinConfiguration N)) : Integrable K p.toMeasure :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  change _ = ∫ σ, H σ ∂mass μ ν
  rw [mass, integral_add_measure (hi hH μ) (hi hH ν), hμ G hg hgd, hν G hg hgd,
    hμ H hH hdep, hν H hH hdep,
    ← integral_sub (hi ((hg.fun_mul hf).fun_mul ha) ρ) (hi ((hg.fun_mul hf).fun_mul hb) ρ),
    ← integral_add (hi ((hH.fun_mul hf).fun_mul ha) ρ) (hi ((hH.fun_mul hf).fun_mul hb) ρ)]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [H, ← mul_sub, ← mul_add]
  rw [mul_right_comm (G σ) (signed _ _) (F σ), mul_assoc (G σ * F σ), signed_mul (hp σ) (hq σ)]

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
