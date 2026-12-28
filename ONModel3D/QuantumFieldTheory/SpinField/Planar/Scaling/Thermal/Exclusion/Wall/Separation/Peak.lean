module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Table

/-! The largest of finitely many magnetic scores is itself a decision.
Its expectation controls the total cost of the best charge prediction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory
open scoped Classical

variable {Γ I : Type*} {s : Finset Γ} {F : Γ → Decision I}
  {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ] {b : (I → ℝ) → Γ}

private theorem read_max (F G : Decision I) (x : I → ℝ) :
    (slide F (slide G F (-1)) 1).read x = max (F.read x) (G.read x) := by
  rw [read_slide,read_slide,neg_one_mul,one_mul,← sub_eq_add_neg]
  have h := F.bound x
  have h' := G.bound x
  rw [min_eq_right (show G.read x - F.read x ≤ 1 by linarith only [h.1,h'.2])]
  rcases le_total (F.read x) (G.read x) with h₁ | h₁
  · rw [max_eq_right (sub_nonneg.mpr h₁),add_sub_cancel, min_eq_right h'.2,
      max_eq_right h'.1,max_eq_right h₁]
  rw [max_eq_left (sub_nonpos.mpr h₁),add_zero,min_eq_right h.2,
    max_eq_right h.1,max_eq_left h₁]

theorem peak (F : Γ → Decision I) (hs : s.Nonempty) :
    ∃ M : Decision I, (∀ x, ∃ k ∈ s, M.read x = (F k).read x) ∧
      ∀ x, ∀ k ∈ s, (F k).read x ≤ M.read x := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert k s _ ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨G,hg,ht⟩ := ih hn
      refine ⟨slide (F k) (slide G (F k) (-1)) 1,fun x => ?_,fun x g hg' => ?_⟩
      · rw [read_max]
        rcases le_total ((F k).read x) (G.read x) with h | h
        · obtain ⟨a,ha,he⟩ := hg x
          exact ⟨a,Finset.mem_insert_of_mem ha,(max_eq_right h).trans he⟩
        exact ⟨k,Finset.mem_insert_self ..,max_eq_left h⟩
      rw [read_max]
      rcases Finset.mem_insert.mp hg' with rfl | ha
      · exact le_max_left ..
      exact (ht x g ha).trans (le_max_right ..)
    rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    exact ⟨F k,by simp,by simp⟩

theorem peak_risk [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    {M : Decision I} (hb : Measurable b)
    (hm : ∀ x, ∀ k ∈ s, (F k).read x ≤ M.read x) :
    1 + (∑ k ∈ s, ∫ x, (F k).read x ∂μ) - 2 * (∫ x, M.read x ∂μ) ≤
      1 - μ.real (b ⁻¹' (s : Set Γ)) +
        ∑ k ∈ s, (F k).cost (μ.restrict {x | b x = k}ᶜ) (μ.restrict {x | b x = k}) := by
  let E := fun k => {x | b x = k}
  have he (k) : MeasurableSet (E k) := hb (measurableSet_singleton k)
  have hc (k) : (F k).cost (μ.restrict (E k)ᶜ) (μ.restrict (E k)) =
      (∫ x, (F k).read x ∂μ) + μ.real (E k) -
        2 * (∫ x, (E k).indicator (F k).read x ∂μ) := by
    rw [Decision.cost,setIntegral_compl (he k) ((F k).first μ),
      integral_sub (integrable_const _) ((F k).first _),setIntegral_const,
      smul_eq_mul,mul_one,integral_indicator (he k)]
    ring
  have hi (k) (_ : k ∈ s) := ((F k).first μ).indicator (he k)
  have he' : ∑ k ∈ s, (∫ x, (E k).indicator (F k).read x ∂μ) ≤ ∫ x, M.read x ∂μ := by
    rw [← integral_finsetSum s hi]
    refine integral_mono (integrable_finsetSum s hi) (M.first μ) fun x => ?_
    change (∑ k ∈ s, (E k).indicator (F k).read x) ≤ M.read x
    by_cases hx : b x ∈ s
    · rw [Finset.sum_eq_single_of_mem (b x) hx
        (fun k _ hk => Set.indicator_of_notMem hk.symm _),
        Set.indicator_of_mem (show x ∈ E (b x) from rfl)]
      exact hm x _ hx
    rw [Finset.sum_eq_zero (fun k hk =>
      Set.indicator_of_notMem (show x ∉ E k from fun h => hx ((show b x = k from h) ▸ hk)) _)]
    exact (M.bound x).1
  have hz : ∑ k ∈ s, μ.real (E k) = μ.real (b ⁻¹' (s : Set Γ)) :=
    sum_measureReal_preimage_singleton s fun k _ => he k
  rw [← hz,Finset.sum_congr (s₁ := s) rfl (fun k _ => hc k),
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [he']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
