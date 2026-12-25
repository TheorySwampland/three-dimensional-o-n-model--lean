module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Stop
public import Mathlib.Probability.Moments.Basic

/-! The blocks exceed a large multiple of the variance with an exponentially small probability, the
condition on the kept event in non-gaussianity/positive/active.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- One component of a window beyond a multiple of the variance. -/
theorem component_tail (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (S : Finset Site)
    {f : Site → ℝ} (hf : ∀ x, 0 ≤ f x) (k i : Fin N) {M : ℝ} (hM : 0 < M) :
    ν.toMeasure.real {σ | M * (∫ σ, weightedSpin S f σ i ^ 2 ∂ν.toMeasure) < weightedSpin S f σ k ^ 2} ≤
      2 * Real.exp (-(M/2)) := by
  have hs := spinSymmetric_of_isotropic h.isotropic
  let V := ∫ σ, weightedSpin S f σ k ^ 2 ∂ν.toMeasure
  have hk : (∫ σ, weightedSpin S f σ i ^ 2 ∂ν.toMeasure) = V := (mean_square hs k i).symm
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have hc := continuous_weightedSpin_apply N S f k
  have hi (t : ℝ) : Integrable (fun σ => Real.exp (t * weightedSpin S f σ k)) ν.toMeasure :=
    integrable ν (Real.continuous_exp.comp (continuous_const.mul hc))
  have he (t : ℝ) : ProbabilityTheory.mgf (fun σ => weightedSpin S f σ k) ν.toMeasure t ≤
      Real.exp (t^2 * V / 2) :=
    QuantumFieldTheory.SpinField.OrderedPhase.Flat.integral_exp_weightedSpin_le hs
      h.stationary (Flat.boundary_input hN h).1.pressure S f hf k t
  rw [hk]
  rcases hV.eq_or_lt with h0 | h0
  · have h₁ : ∀ᵐ σ ∂ν.toMeasure, weightedSpin S f σ k ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun σ => sq_nonneg _) (integrable ν (hc.pow 2))).mp h0.symm
    have h₂ : ν.toMeasure.real {σ | M * V < weightedSpin S f σ k ^ 2} = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun σ hσ => ?_) h₁
      have hσ' : M * V < weightedSpin S f σ k ^ 2 := hσ
      rw [← h0,mul_zero] at hσ'
      exact hσ'.ne'
    rw [h₂]
    positivity
  · let t : ℝ := √(M/V)
    have ht : 0 ≤ t := Real.sqrt_nonneg _
    have ht2 : t^2 * V = M := by
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    have hts : t * √(M*V) = M := by
      rw [← Real.sqrt_mul (by positivity),show M/V*(M*V) = M^2 by field_simp,Real.sqrt_sq hM.le]
    have h₁ := ProbabilityTheory.measure_ge_le_exp_mul_mgf (√(M*V)) ht (hi t)
    have h₂ := ProbabilityTheory.measure_le_le_exp_mul_mgf (-√(M*V)) (neg_nonpos.mpr ht) (hi (-t))
    have h₃ : Real.exp (-t * √(M*V)) * ProbabilityTheory.mgf (fun σ => weightedSpin S f σ k)
        ν.toMeasure t ≤ Real.exp (-(M/2)) := by
      refine (mul_le_mul_of_nonneg_left (he t) (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add,ht2]
      congr 1
      linarith
    have h₄ : Real.exp (-(-t) * -√(M*V)) * ProbabilityTheory.mgf (fun σ => weightedSpin S f σ k)
        ν.toMeasure (-t) ≤ Real.exp (-(M/2)) := by
      refine (mul_le_mul_of_nonneg_left (he (-t)) (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add,neg_sq,ht2]
      congr 1
      linarith
    have h₅ : {σ | M * V < weightedSpin S f σ k ^ 2} ⊆ {σ | √(M*V) ≤ weightedSpin S f σ k} ∪
        {σ | weightedSpin S f σ k ≤ -√(M*V)} := fun σ hσ => by
      have h₆ : √(M*V) ≤ |weightedSpin S f σ k| := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (le_of_lt hσ)
      rcases le_abs.mp h₆ with h₇ | h₇
      · exact .inl h₇
      · exact .inr (by change _ ≤ _; linarith)
    refine (measureReal_mono h₅).trans ((measureReal_union_le _ _).trans ?_)
    linarith [h₁.trans h₃,h₂.trans h₄]

open scoped Classical in
/-- Both blocks stay below a large multiple of the variance with a large probability. -/
theorem block_tail (h : Setting β ν i j) {φ : RealTest} (hφ : IsWindow φ) {R : ℕ} (hR : 0 < R)
    {M : ℝ} (hM : 0 < M) : (∫ σ, (1 - if ∀ b, |blocks φ i j R b σ| ≤ M * variance φ i ν R then (1:ℝ)
      else 0) ∂ν.toMeasure) ≤ 2 * N * Real.exp (-(M/(2*N))) := by
  have hN : 2 ≤ N.val := by have := h.lower; omega
  have hN0 : (0:ℝ) < N := by exact_mod_cast N.pos
  obtain ⟨S,-,hS⟩ := exists_sites (N := N) hφ.compact hR
  let W (k : Fin N) (σ : SpinConfiguration N) : ℝ := weightedSpin S (weight φ R) σ k
  let B (k : Fin N) : Set (SpinConfiguration N) := {σ | M/N * (∫ σ, W i σ ^ 2 ∂ν.toMeasure) < W k σ ^ 2}
  have hB (k : Fin N) : ν.toMeasure.real (B k) ≤ 2 * Real.exp (-(M/(2*N))) := by
    refine (component_tail hN h.state S (fun x => hφ.nonneg _) k i (by positivity : 0 < M/N)).trans_eq ?_
    congr 3
    field_simp
  have hv : variance φ i ν R = ∫ σ, W i σ ^ 2 ∂ν.toMeasure := by simp only [variance,hS,W]
  have hbm (k : Fin N) : MeasurableSet (B k) :=
    measurableSet_lt measurable_const ((continuous_weightedSpin_apply N S (weight φ R) k).measurable.pow_const 2)
  have h₁ (σ : SpinConfiguration N) : (1 - if ∀ b, |blocks φ i j R b σ| ≤ M * variance φ i ν R then
      (1:ℝ) else 0) ≤ ∑ k, (B k).indicator (fun _ => (1:ℝ)) σ := by
    have h0 (k : Fin N) : 0 ≤ (B k).indicator (fun _ => (1:ℝ)) σ :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) σ
    split_ifs with h₂
    · rw [sub_self]
      exact Finset.sum_nonneg fun k _ => h0 k
    · rw [sub_zero]
      have h₃ : ∃ k, σ ∈ B k := by
        by_contra! h₃
        refine h₂ fun b => ?_
        have h₄ (k : Fin N) : W k σ ^ 2 ≤ M/N * variance φ i ν R := by
          rw [hv]
          exact not_lt.mp (h₃ k)
        have h₅ : ∑ k, W k σ ^ 2 ≤ M * variance φ i ν R := by
          refine (Finset.sum_le_sum fun k _ => h₄ k).trans_eq ?_
          rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
          field_simp
        have h₆ (A : Finset (Fin N)) : ∑ k ∈ A, W k σ ^ 2 ≤ M * variance φ i ν R :=
          (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans h₅
        fin_cases b
        · have h₇ := h₆ {i,j}
          rw [Finset.sum_pair h.ne] at h₇
          change |front φ i j R σ| ≤ _
          rw [front_eq hS,plane,abs_of_nonneg (by positivity)]
          exact h₇
        · have h₇ := h₆ (Finset.univ.filter fun k => k ≠ i ∧ k ≠ j)
          change |rest φ i j R σ| ≤ _
          rw [rest_eq hS,others,abs_neg,abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          exact h₇
      obtain ⟨k,hk⟩ := h₃
      refine le_trans ?_ (Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ k))
      rw [Set.indicator_of_mem hk]
  have hi : Integrable (fun σ => ∑ k, (B k).indicator (fun _ => (1:ℝ)) σ) ν.toMeasure :=
    integrable_finsetSum _ fun k _ => (integrable_const (1:ℝ)).indicator (hbm k)
  refine (integral_mono_of_nonneg (ae_of_all _ fun σ => ?_) hi (ae_of_all _ h₁)).trans ?_
  · change (0:ℝ) ≤ 1 - _
    split_ifs <;> norm_num
  · rw [integral_finsetSum _ fun k _ => (integrable_const (1:ℝ)).indicator (hbm k)]
    have h₂ (k : Fin N) : ∫ σ, (B k).indicator (fun _ => (1:ℝ)) σ ∂ν.toMeasure ≤
        2 * Real.exp (-(M/(2*N))) := by
      rw [integral_indicator_const _ (hbm k),smul_eq_mul,mul_one]
      exact hB k
    refine (Finset.sum_le_sum fun k _ => h₂ k).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
