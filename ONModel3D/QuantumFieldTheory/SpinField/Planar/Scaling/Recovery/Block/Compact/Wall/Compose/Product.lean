module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Wall.Compose.Definition

/-! Integrating out the intermediate configuration preserves
continuity. The diagonal identity at the second step can be tested
against an additional bounded factor carried by the first step. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Wall

open MeasureTheory StatisticalMechanics
open Cell (information)
local notation "Ω" => SpinConfiguration 2

variable {μ : Measure Ω} {K R F : Ω × Ω → ℝ} {A B : Set Site}

theorem scaled (h : Represents μ (information A) (information B) K)
    (hm : Measurable[(information A).prod (information B)] F)
    {M : ℝ} (hp : 0 < M) (hb : ∀ q, F q ∈ Set.Icc (0:ℝ) M) :
    (∫ σ, F (σ,σ) ∂μ) = ∫ q, K q * F q ∂μ.prod μ := by
  have he := h (fun q => F q / M) (hm.div_const M)
    (fun q => ⟨div_nonneg (hb q).1 hp.le,(div_le_one hp).mpr (hb q).2⟩)
  simp only [← mul_div_assoc,integral_div] at he
  exact (div_left_inj₀ hp.ne').mp he

theorem slice (h : Represents μ (information A) (information B) R)
    (hc : Continuous K) (hk : ∀ q, 0 ≤ K q)
    (ha : ∀ σ, DependsOn (fun ω => K (σ,ω)) A)
    (hf : ∀ σ, Measurable[information B] (fun τ => F (σ,τ)))
    (hb : ∀ q, F q ∈ Set.Icc (0:ℝ) 1) (σ : Ω) :
    (∫ τ, K (σ,τ) * F (σ,τ) ∂μ) =
      ∫ p, R p * (K (σ,p.1) * F (σ,p.2)) ∂μ.prod μ := by
  let P : C(Ω × Ω, ℝ) := ⟨K,hc⟩
  have hm : Measurable[information A] (fun ω => K (σ,ω)) :=
    Cell.measurable_local ((continuous_curry σ hc).measurable) (ha σ)
  refine scaled (F := fun p => K (σ,p.1) * F (σ,p.2)) h
    ((hm.comp measurable_fst).mul ((hf σ).comp measurable_snd))
    (add_pos_of_nonneg_of_pos (norm_nonneg P) one_pos) ?_
  intro p
  refine ⟨mul_nonneg (hk _) (hb _).1, (mul_le_of_le_one_right (hk _) (hb _).2).trans ?_⟩
  exact (le_abs_self _).trans ((P.norm_coe_le_norm _).trans (le_add_of_nonneg_right zero_le_one))

variable [IsFiniteMeasure μ]

theorem continuous_merge (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : Continuous K) (hr : Continuous R) :
    Continuous fun q : Ω × Ω => ∫ ω, K (q.1,ω) * R (ω,q.2) ∂μ := by
  let U (q : Ω × Ω) (ω : Ω) := K (q.1,ω) * R (ω,q.2)
  have hu : Continuous U.uncurry :=
    (hc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
      (hr.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := μ) hu isCompact_univ

theorem combine (h : Represents μ (information A) (information B) R)
    (hc : Continuous K) (hr : Continuous R) (hk : ∀ q, 0 ≤ K q)
    (ha : ∀ σ, DependsOn (fun ω => K (σ,ω)) A)
    (hm : Measurable F) (hf : ∀ σ, Measurable[information B] (fun τ => F (σ,τ)))
    (hb : ∀ q, F q ∈ Set.Icc (0:ℝ) 1) :
    (∫ q, K q * F q ∂μ.prod μ) =
      ∫ q, (∫ ω, K (q.1,ω) * R (ω,q.2) ∂μ) * F q ∂μ.prod μ := by
  have hi {L : Ω × Ω → ℝ} (hl : Continuous L) :
      Integrable (fun q => L q * F q) (μ.prod μ) :=
    (hl.integrable_of_hasCompactSupport (.of_compactSpace _)).mul_bdd
      hm.aestronglyMeasurable (.of_forall fun q =>
        (Real.norm_of_nonneg (hb q).1).trans_le (hb q).2)
  rw [integral_prod _ (hi hc),integral_prod _ (hi (continuous_merge μ hc hr))]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [slice h hc hk ha hf hb σ]
  have ht : Continuous (fun p : Ω × Ω => R p * K (σ,p.1)) :=
    hr.mul (hc.comp (continuous_const.prodMk continuous_fst))
  have hu : Measurable fun p : Ω × Ω => F (σ,p.2) :=
    hm.comp (measurable_const.prodMk measurable_snd)
  have hL : Integrable (fun p : Ω × Ω => R p * K (σ,p.1) * F (σ,p.2)) (μ.prod μ) :=
    (ht.integrable_of_hasCompactSupport (.of_compactSpace _)).mul_bdd
      hu.aestronglyMeasurable (.of_forall fun p =>
        (Real.norm_of_nonneg (hb (σ,p.2)).1).trans_le (hb (σ,p.2)).2)
  simp_rw [← mul_assoc]
  rw [integral_prod_symm _ hL]
  exact integral_congr_ae (.of_forall fun τ => by
    dsimp only
    rw [← integral_mul_const]
    exact integral_congr_ae (.of_forall fun ω => by dsimp only; rw [mul_comm (R (ω,τ))]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Wall
