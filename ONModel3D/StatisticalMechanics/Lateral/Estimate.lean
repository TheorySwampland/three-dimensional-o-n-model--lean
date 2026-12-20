module

public import ONModel3D.StatisticalMechanics.Lateral.Probe
public import ONModel3D.StatisticalMechanics.Lateral.Entropy
import ONModel3D.StatisticalMechanics.Lateral.Extraction
import ONModel3D.StatisticalMechanics.LayerChain.Color
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Entropy bounds for the squared responses of translated local tests,
os/vector/surface.md, lines 73–88. A fixed coloring separates overlapping windows. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open MeasureTheory

variable {N : ℕ+} {β C : ℝ}

private theorem log_bound_of_product {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    {I Λ V : Finset Site} {F : C(SpinConfiguration N, ℝ)}
    (hd : DependsOn (⇑F) (V : Set Site)) (hμ : IsGibbsState β μ) (hν : IsGibbsState β ν)
    (hΛ : ∀ x ∈ I, move x V ⊆ Λ) {t : Site → ℝ}
    (ht : ∀ x ∈ I, |t x| ≤ 1 / (‖F‖ + 1)) {c : ℝ}
    (he : (∫ σ, ∏ x ∈ I, (1 + t x * F (shift x σ)) ∂ν.toMeasure) ≤ Real.exp c) :
    (∫ σ, ∑ x ∈ I, Real.log (1 + t x * F (shift x σ)) ∂μ.toMeasure) ≤
      c + entropy β Λ μ ν := by
  have hp (x : Site) (hx : x ∈ I) (σ : SpinConfiguration N) :
      0 < 1 + t x * F (shift x σ) := by
    have h : |t x * F (shift x σ)| < 1 := by
      rw [abs_mul]
      have hb : |F (shift x σ)| ≤ ‖F‖ := by
        simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm (shift x σ)
      refine lt_of_le_of_lt (mul_le_mul (ht x hx) hb (abs_nonneg _) (by positivity)) ?_
      rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
      linarith
    linarith only [(abs_lt.mp h).1]
  refine integral_le_entropy (resamplesWindow_of_gibbs hμ Λ) (resamplesWindow_of_gibbs hν Λ)
    ?_ ?_ ?_
  · refine continuous_finsetSum _ fun x hx => ?_
    exact (continuous_const.add ((F.continuous.comp (continuous_shift x)).const_mul (t x))).log
      fun σ => (hp x hx σ).ne'
  · intro σ τ hστ
    refine Finset.sum_congr rfl fun x hx => ?_
    have hh : F (shift x σ) = F (shift x τ) :=
      hd fun y hy => hστ (x + y) (hΛ x hx ((mem_move x y).mpr hy))
    rw [hh]
  · refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun σ => ?_))) he
    dsimp only
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun x hx => Real.exp_log (hp x hx σ)

theorem exists_response_bound (V : Finset Site) (F : C(SpinConfiguration N, ℝ))
    (hd : DependsOn (⇑F) (V : Set Site)) (hC : 0 ≤ C)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (hν : IsGibbsState β ν)
    (he : ∀ I : Finset Site,
      (∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (move x V) (move y V)) →
      ∀ t : Site → ℝ, (∫ σ, ∏ x ∈ I, (1 + t x * F (shift x σ)) ∂ν.toMeasure) ≤
        Real.exp (C * ∑ x ∈ I, t x ^ 2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ μ, IsGibbsState β μ → ∀ I Λ : Finset Site,
      (∀ x ∈ I, move x V ⊆ Λ) → (∑ x ∈ I, response μ F x ^ 2) ≤ K * entropy β Λ μ ν := by
  obtain ⟨m, p, _, hp⟩ := LayerChain.exists_coloring V
  let ε := 1 / (‖F‖ + 1)
  have hε : 0 < ε := by unfold ε; positivity
  let A := extractionConstant ‖F‖ C ε
  have hA : 0 ≤ A := extractionConstant_nonneg (norm_nonneg _) hC hε
  refine ⟨m * A, mul_nonneg (Nat.cast_nonneg _) hA, ?_⟩
  intro μ hμ I Λ hΛ
  have hclass (i : Fin m) :
      (∑ x ∈ I with p x = i, response μ F x ^ 2) ≤ A * entropy β Λ μ ν := by
    let J := I.filter (fun x => p x = i)
    have hdis : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → Disjoint (move x V) (move y V) :=
      fun x hx y hy hxy => hp x y hxy
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    have hsub : ∀ x ∈ J, move x V ⊆ Λ := fun x hx => hΛ x (Finset.mem_filter.mp hx).1
    simp_rw [response_eq]
    refine sum_sq_integral_le J μ.toMeasure (fun x σ => F (shift x σ)) (norm_nonneg F)
      hC hε (fun x _ => (F.continuous.comp (continuous_shift x)).measurable) ?_ ?_
    · intro x _ σ
      simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm (shift x σ)
    · exact fun t ht => log_bound_of_product hd hμ hν hsub ht (he J hdis t)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hclass i)
  rwa [Finset.sum_fiberwise, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc] at hs

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
