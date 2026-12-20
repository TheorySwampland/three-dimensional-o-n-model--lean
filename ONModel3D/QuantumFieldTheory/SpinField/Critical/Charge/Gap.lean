module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Moment

/-! The two strict inequalities used in the chord reduction. They
depend linearly on a reference measure. Both observables are real,
including when the generating function has complex-valued terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

open MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped ComplexConjugate

variable {Ω : Type}

def expGap (P Q : Ω → ℂ) (d : ℝ) (ω : Ω) : ℝ :=
  (Complex.exp (P ω + conj (Q ω))).re - Real.exp d

def pairGap (P Q : Ω → ℂ) (d : ℝ) (ω : Ω) : ℝ :=
  d - (P ω * conj (Q ω)).re

theorem continuous_expGap [TopologicalSpace Ω] {P Q : Ω → ℂ}
    (hp : Continuous P) (hq : Continuous Q) (d : ℝ) : Continuous (expGap P Q d) :=
  (Complex.continuous_re.comp (hp.add hq.star).cexp).sub continuous_const

theorem continuous_pairGap [TopologicalSpace Ω] {P Q : Ω → ℂ}
    (hp : Continuous P) (hq : Continuous Q) (d : ℝ) : Continuous (pairGap P Q d) :=
  continuous_const.sub (Complex.continuous_re.comp (hp.mul hq.star))

theorem strict_gap [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {P Q : Ω → ℂ}
    (hexp : Integrable (fun ω => Complex.exp (P ω + conj (Q ω))) μ)
    (hpair : Integrable (fun ω => (P ω * conj (Q ω)).re) μ)
    (h : Real.exp (∫ ω, (P ω * conj (Q ω)).re ∂μ) <
      (∫ ω, Complex.exp (P ω + conj (Q ω)) ∂μ).re) :
    ∃ d, 0 < (∫ ω, expGap P Q d ω ∂μ) ∧ 0 < (∫ ω, pairGap P Q d ω ∂μ) := by
  have hpos := lt_trans (Real.exp_pos _) h
  obtain ⟨d,hd,h'⟩ := exists_between ((Real.lt_log_iff_exp_lt hpos).mpr h)
  have ht := (Real.lt_log_iff_exp_lt hpos).mp h'
  have hi : Integrable (fun ω => (Complex.exp (P ω + conj (Q ω))).re) μ :=
    Complex.reCLM.integrable_comp hexp
  have he := Complex.reCLM.integral_comp_comm hexp
  change (∫ ω, (Complex.exp (P ω + conj (Q ω))).re ∂μ) =
    (∫ ω, Complex.exp (P ω + conj (Q ω)) ∂μ).re at he
  refine ⟨d,?_,?_⟩
  · unfold expGap
    rw [integral_sub hi (integrable_const _),he,integral_const,probReal_univ,one_smul]
    exact sub_pos.mpr ht
  · unfold pairGap
    rw [integral_sub (integrable_const _) hpair,integral_const,probReal_univ,one_smul]
    exact sub_pos.mpr hd

variable {N : ℕ+} {T : Type} [Fintype T] [AddCommGroup T]

theorem torus_pair_bound_of_gap {β : ℝ} {π : Site →+ T} {i j : Fin N}
    (h : ∀ p q : T → ℝ, 0 ≤ p → 0 ≤ q → ∀ d : ℝ,
      0 < (∫ η, expGap (source i j p) (source i j q) d η * torusWeight β π η ∂spinProduct N T) →
      0 < (∫ η, pairGap (source i j p) (source i j q) d η * torusWeight β π η ∂spinProduct N T) →
      False) : HasPairBound (torusLaw N β π) i j := by
  intro p q hp hq
  rw [← integral_source_pair]
  by_contra! hneg
  have hP := continuous_source i j p
  have hQ := continuous_source i j q
  obtain ⟨d,he,hg⟩ := strict_gap (P := source i j p) (Q := source i j q)
    ((hP.add hQ.star).cexp.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((Complex.continuous_re.comp (hP.mul hQ.star)).integrable_of_hasCompactSupport
      (.of_compactSpace _)) hneg
  rw [integral_torusLaw,div_pos_iff_of_pos_right (torusPartition_pos _ _ _)] at he hg
  exact h p q hp hq d he hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
end
