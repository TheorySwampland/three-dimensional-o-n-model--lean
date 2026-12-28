module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Reference

/-! Integrate a reference-drift bound after observing a third block of channels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision


variable {Ω K U : Type} [MeasurableSpace Ω] [Fintype K] [Fintype U]
    {T : K → Ω → ℝ} {S : U → Ω → ℝ} {X : Ω → ℝ}

def shifted (μ : ProbabilityMeasure Ω) (T : K → Ω → ℝ) (S : U → Ω → ℝ)
    (X : Ω → ℝ) (c : ℝ) (q : Sample Ω K × (U → ℝ)) : ℝ :=
  ((∫ x, X x ∂post μ (Sum.elim T S) (Sum.elim q.1.2 (report S (q.1.1,q.2)))) - c) ^ 2

omit [Fintype K] [Fintype U] in
theorem measurable_elim (ht : ∀ k, Measurable (T k)) (hs : ∀ u, Measurable (S u))
    (i : K ⊕ U) : Measurable (Sum.elim T S i) := by
  cases i with
  | inl k => exact ht k
  | inr u => exact hs u

theorem measurable_shifted (μ : ProbabilityMeasure Ω)
    (ht : ∀ k, Measurable (T k)) (hs : ∀ u, Measurable (S u)) (hx : Measurable X) (c : ℝ) :
    Measurable (shifted μ T S X c) := by
  have hy : Measurable (fun q : Sample Ω K × (U → ℝ) =>
      Sum.elim q.1.2 (report S (q.1.1,q.2))) := by
    refine Measurable.of_eval fun i => ?_
    cases i with
    | inl k => exact (measurable_pi_apply k).comp measurable_fst.snd
    | inr u =>
      have hr : Measurable (fun q : Sample Ω K × (U → ℝ) => report S (q.1.1,q.2)) :=
        (measurable_report hs).comp (measurable_fst.fst.prodMk measurable_snd)
      exact (measurable_pi_apply u).comp hr
  exact ((measurable_post_mean μ (measurable_elim ht hs) hy (F := fun _ => X)
    (hx.comp measurable_snd)).sub measurable_const).pow_const 2

variable [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [CompactSpace Ω]

theorem average_reference (μ : ProbabilityMeasure Ω) (hT : ∀ k, Continuous (T k))
    (hS : ∀ u, Continuous (S u)) (hX : Continuous X) (c : ℝ) :
    Integrable (fun z => ∫ p, (mean (posteriorLaw μ hT z) S X p - c) ^ 2
      ∂(post μ T z).prod (Heat.noise U)) (Heat.observed μ.toMeasure (signal T) 1) ∧
    (∫ z, ∫ p, (mean (posteriorLaw μ hT z) S X p - c) ^ 2
       ∂(post μ T z).prod (Heat.noise U) ∂Heat.observed μ.toMeasure (signal T) 1) =
      ∫ p, (mean μ (Sum.elim T S) X p - c) ^ 2 ∂μ.toMeasure.prod (Heat.noise (K ⊕ U)) := by
  have ht := fun k => (hT k).measurable
  have hs := fun u => (hS u).measurable
  obtain ⟨D, hd⟩ := compact_bound hX
  have hb (q : Sample Ω K × (U → ℝ)) : |shifted μ T S X c q| ≤ (D + |c|) ^ 2 := by
    let y := Sum.elim q.1.2 (report S (q.1.1,q.2))
    have hp := post_probability μ (measurable_elim ht hs) y
    rw [shifted, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      (add_le_add (abs_mean (post μ (Sum.elim T S) y) hd) le_rfl)) 2
  have hu := average_stage μ ht (measurable_shifted μ ht hs hX.measurable c) hb
  have h₁ (z : K → ℝ) (p : Sample Ω U) :
      (mean (posteriorLaw μ hT z) S X p - c) ^ 2 = shifted μ T S X c ((p.1,z),p.2) := by
    change ((∫ x, X x ∂post (posteriorLaw μ hT z) S (report S p)) - c) ^ 2 = _
    rw [posterior_mean_split μ hT hS X z (report S p)]
    rfl
  have h₂ (p : Sample Ω (K ⊕ U)) :
      shifted μ T S X c (atOutput T (regroup p).1, (regroup p).2) =
        (mean μ (Sum.elim T S) X p - c) ^ 2 := by
    have he : Sum.elim (report T (regroup p).1) (report S (p.1,(regroup p).2)) =
        report (Sum.elim T S) p := by
      funext i
      cases i <;> rfl
    change ((∫ x, X x ∂post μ (Sum.elim T S)
      (Sum.elim (report T (regroup p).1) (report S (p.1,(regroup p).2)))) - c) ^ 2 = _
    rw [he]
    rfl
  simp_rw [h₁]
  exact ⟨hu.1, hu.2.trans (integral_congr_ae (.of_forall h₂))⟩

variable {I J : Type} [Fintype I] [Fintype J] {A : I → Ω → ℝ} {B : J → Ω → ℝ}

theorem information_conditioned (μ : ProbabilityMeasure Ω)
    (hT : ∀ k, Continuous (T k)) (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j))
    (c : I → ℝ) :
    (∫ z, 2 * information (posteriorLaw μ hT z) A B 1 1
      ∂Heat.observed μ.toMeasure (signal T) 1) ≤
    ∑ i, ∫ p, (mean μ (Sum.elim T (two A B 1 1)) (A i) p - c i) ^ 2
      ∂μ.toMeasure.prod (Heat.noise (K ⊕ (I ⊕ J))) := by
  have hp (i) := average_reference μ hT (continuous_two hA hB 1 1) (hA i) (c i)
  have ht := Heat.probability_observed μ.toMeasure
    (measurable_signal (fun k => (hT k).measurable)) 1
  have hi := integrable_finsetSum Finset.univ fun i _ => (hp i).1
  refine (integral_mono_of_nonneg (.of_forall fun z =>
    mul_nonneg zero_le_two (information_nonneg _ hA hB)) hi
      (.of_forall fun z => information_le_reference _ hA hB c)).trans_eq ?_
  rw [integral_finsetSum _ (fun i _ => (hp i).1)]
  exact Finset.sum_congr rfl fun i _ => (hp i).2

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
