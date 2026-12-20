module

public import ONModel3D.StatisticalMechanics.LayerChain.Color

/-! Compare one color class at a time as in center-plane/short.md, lines 22–24.
Subtracting the logarithm of the constant term normalizes the exponential
exactly for each class, including empty classes. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    {S W : Finset Site} {n m : ℕ} {b c K : ℝ}

theorem sum_log_residual_le (hg : IsGibbsState β μ) (Λ : Finset Site)
    (F : C(Pattern N S, ℝ)) (p : Site → Fin m)
    (hd : ∀ x y, x ≠ y → p x = p y → Disjoint (move x (window Λ S)) (move y (window Λ S)))
    (hb : 0 < b) (hD : ∀ σ, 0 < b + c * residual β Λ F σ)
    (hW : ∀ x ∈ box n, move x (window Λ S) ⊆ W)
    (hν : ∀ H : SpinConfiguration N → ℝ, Continuous H → DependsOn H (W : Set Site) →
      (∫ σ, Real.exp (H σ) ∂μ.toMeasure) ≤ 1 → (∫ σ, H σ ∂ν.toMeasure) ≤ K) :
    (∑ x ∈ box n, ∫ σ, Real.log (b + c * residual β Λ F (shift x σ)) ∂ν.toMeasure) ≤
      (m : ℝ) * K + ((box n).card : ℝ) * Real.log b := by
  let L (x : Site) (σ : SpinConfiguration N) := Real.log (b + c * residual β Λ F (shift x σ))
  have hc (x : Site) : Continuous (L x) :=
    (continuous_const.add (((residual β Λ F).continuous.comp
      (continuous_shift x)).const_mul c)).log fun σ => (hD (shift x σ)).ne'
  have hclass (i : Fin m) :
      (∑ x ∈ box n with p x = i, ((∫ σ, L x σ ∂ν.toMeasure) - Real.log b)) ≤ K := by
    let J := (box n).filter fun x => p x = i
    let H (σ : SpinConfiguration N) := ∑ x ∈ J, (L x σ - Real.log b)
    have hcont : Continuous H := continuous_finsetSum _ fun x _ => (hc x).sub continuous_const
    have hdep : DependsOn H (W : Set Site) := by
      intro σ τ he
      refine Finset.sum_congr rfl fun x hx => ?_
      have hr : residual β Λ F (shift x σ) = residual β Λ F (shift x τ) :=
        residual_depends β Λ F (fun z hz =>
          he (x + z) (hW x (Finset.mem_filter.mp hx).1 ((mem_move x z).mpr hz)))
      simp only [L, hr]
    have hdis : ∀ x ∈ J, ∀ y ∈ J, x ≠ y →
        Disjoint (move x (window Λ S)) (move y (window Λ S)) :=
      fun x hx y hy hxy => hd x y hxy
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    have hexp : (∫ σ, Real.exp (H σ) ∂μ.toMeasure) = 1 := by
      simp only [H, Real.exp_sum, L, Real.exp_sub, Real.exp_log hb, Real.exp_log (hD _),
        Finset.prod_div_distrib, Finset.prod_const]
      rw [integral_div, integral_residual_prod hg Λ F b c J hdis, div_self (pow_ne_zero _ hb.ne')]
    have hi (x : Site) : Integrable (L x) ν.toMeasure :=
      (hc x).integrable_of_hasCompactSupport (.of_compactSpace _)
    have h := hν H hcont hdep hexp.le
    unfold H at h
    rw [integral_finsetSum J (f := fun x σ => L x σ - Real.log b)
      (fun x _ => (hi x).sub (integrable_const _))] at h
    simpa only [integral_sub (hi _) (integrable_const _), integral_const, probReal_univ,
      one_smul] using h
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hclass i)
  rw [Finset.sum_fiberwise, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at hs
  exact sub_le_iff_le_add.mp hs

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
