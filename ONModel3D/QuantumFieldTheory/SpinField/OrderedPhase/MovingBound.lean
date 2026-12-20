module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Subsequence
import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Ward

/-! Replacing one test in a product. The changing factor needs only a
second moment. The other factors have a common square-integral bound
from the uniform even moments at the order of this finite product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {v : SpinSpace N} {R : ℕ → Scale}

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

private theorem eventually_fluctuation_even (he : InfraredControl β ν) (hβ : 0 < β)
    (hv : magnetization ν = v) (hR : Tendsto R atTop atTop) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ f : SpinTest N,
      (∫ σ, (fluctuation v (R j) σ f)^(2*m) ∂ν.toMeasure) ≤ C * (sampleSeminorm N f)^(2*m) := by
  let one : Scale := ⟨1,zero_lt_one⟩
  let T (j : ℕ) := max (R j) one
  have hb (j) : 1 ≤ (T j).val := le_max_right (R j) one
  obtain ⟨C,hC,H⟩ := uniform_fluctuation_moments_of_infrared he hβ hv hb m
  refine ⟨C,hC,?_⟩
  filter_upwards [hR.eventually (eventually_ge_atTop one)] with j hj
  intro f
  have h := (H j f).2
  dsimp only at h
  have hc : Continuous (fun ω : Field N => (ω f)^(2*m)) := (continuous_eval_const f).pow _
  rw [show T j = R j from max_eq_left hj,ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_fluctuation v (R j)).measurable.aemeasurable
      hc.aestronglyMeasurable] at h
  exact h

private theorem sq_prod_bound {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    (∏ i ∈ s, x i)^2 ≤ 1 + ∑ i ∈ s, x i ^ (2*s.card) := by
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨a,ha,hm⟩ := s.exists_max_image (fun i => x i ^ 2) h
  rw [← Finset.prod_pow]
  refine (Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) hm).trans ?_
  rw [Finset.prod_const,← pow_mul]
  exact (Finset.single_le_sum (fun i _ => (even_two_mul s.card).pow_nonneg (x i)) ha).trans
    (le_add_of_nonneg_left zero_le_one)

private theorem integral_sq_prod_bound {ι : Type*} (s : Finset ι)
    (F : ι → SpinConfiguration N → ℝ) (hF : ∀ i, Continuous (F i)) :
    (∫ σ, (∏ i ∈ s, F i σ)^2 ∂ν.toMeasure) ≤
      1 + ∑ i ∈ s, ∫ σ, (F i σ)^(2*s.card) ∂ν.toMeasure := by
  have hs := (continuous_finsetProd s (fun i _ => hF i)).pow 2
  have hi (i : ι) (_ : i ∈ s) :
      Integrable (fun σ => F i σ ^ (2*s.card)) ν.toMeasure :=
    ((hF i).pow _).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_mono (hs.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((integrable_const (1 : ℝ)).add (integrable_finsetSum s hi))
    (fun σ => sq_prod_bound s (fun i => F i σ))).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (integrable_finsetSum s hi),integral_const,
    probReal_univ,one_smul,integral_finsetSum s hi]

/-- In a finite product of convergent tests, a single test tending to
zero makes the expectation tend to zero. The remaining family may be empty. -/
theorem tendsto_fluctuation_mul_prod_zero (he : InfraredControl β ν) (hβ : 0 < β)
    (hv : magnetization ν = v) (hR : Tendsto R atTop atTop) {ι : Type*}
    {d : ℕ → SpinTest N} (hd : Tendsto d atTop (𝓝 0))
    {f : ℕ → ι → SpinTest N} {g : ι → SpinTest N}
    (hf : ∀ i, Tendsto (fun j => f j i) atTop (𝓝 (g i))) (s : Finset ι) :
    Tendsto (fun j => ∫ σ, fluctuation v (R j) σ (d j) *
      ∏ i ∈ s, fluctuation v (R j) σ (f j i) ∂ν.toMeasure) atTop (𝓝 0) := by
  obtain ⟨D,hD,HD⟩ := eventually_fluctuation_even he hβ hv hR 1
  obtain ⟨C,_,HC⟩ := eventually_fluctuation_even he hβ hv hR s.card
  let B (w : ι → SpinTest N) := 1 + ∑ i ∈ s, C * (sampleSeminorm N (w i))^(2*s.card)
  have ht : Tendsto (fun j => B (f j)) atTop (𝓝 (B g)) :=
    tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ =>
      (((continuous_sampleSeminorm N).continuousAt.tendsto.comp (hf i)).pow _).const_mul C)
  have hz : Tendsto (fun j => D * (sampleSeminorm N (d j))^2) atTop (𝓝 0) := by
    simpa using (((continuous_sampleSeminorm N).continuousAt.tendsto.comp hd).pow 2).const_mul D
  have hu := (ht.mul hz).sqrt
  rw [mul_zero,Real.sqrt_zero] at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [HD,HC] with j hD' hC'
  rw [Real.norm_eq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  let F (i : ι) (σ : SpinConfiguration N) := fluctuation v (R j) σ (f j i)
  have hF (i) : Continuous (F i) := continuous_fluctuation_eval v (R j) _
  refine (Infrared.integral_product_sq_le ν (continuous_fluctuation_eval v (R j) (d j))
    (continuous_finsetProd s fun i _ => hF i)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hD' (d j)) (integral_nonneg fun _ => sq_nonneg _)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hD (sq_nonneg _))
  exact (integral_sq_prod_bound s F hF).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun i _ => hC' (f j i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
