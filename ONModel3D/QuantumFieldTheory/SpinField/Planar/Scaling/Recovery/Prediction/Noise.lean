module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Prediction.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Noise.Shift

/-! Smoothing against a fixed absolutely continuous product noise
has a common modulus for all bounded measurable tests. Translating
the test reduces every comparison to continuity at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Prediction

open Filter MeasureTheory Stress.Fixed.Gap
open Report (Test smooth_dist shiftDensity baseDensity continuous_shiftDensity smooth_test)

variable {m : ℕ} {noise : ProbabilityMeasure ℝ} {d : ℝ}

private theorem shift (noise : ProbabilityMeasure ℝ)
    (q : (Fin m → ℝ) → ℝ) (v u : Fin m → ℝ) :
    Report.smooth noise (fun t => q (t + u)) (v-u) = Report.smooth noise q v := by
  simp [Report.smooth,add_assoc]

theorem modulus (hn : noise.toMeasure ≪ volume) (m : ℕ) (hd : 0 < d) :
    ∃ B : ℝ, 0 < B ∧ ∀ q : (Fin m → ℝ) → ℝ, Test q 1 → ∀ v u,
      |Report.smooth noise q v - Report.smooth noise q u| ≤
        d + B * ∑ i, cost (v i) (u i) := by
  obtain ⟨δ,hδ,hw⟩ := Metric.continuousAt_iff.mp
    ((continuous_shiftDensity (baseDensity noise m)).continuousAt (x := 0)) d hd
  let t := min 1 δ
  have ht : 0 < t := lt_min zero_lt_one hδ
  refine ⟨2/t,by positivity,fun q hq v u => ?_⟩
  have h₀ (i : Fin m) (_ : i ∈ Finset.univ) : 0 ≤ cost (v i) (u i) := cost_nonneg ..
  by_cases h : dist v u < t
  · have hab := hw (x := v-u) (by
      rw [dist_zero_right,← dist_eq_norm]
      exact h.trans_le (min_le_right ..))
    have h₁ := hq.comp (measurable_id.add (measurable_const (a := u)))
    have h₂ := (smooth_dist hn h₁ (v-u) 0).trans_lt hab
    change dist (Report.smooth noise (fun z => q (z+u)) (v-u))
      (Report.smooth noise (fun z => q (z+u)) 0) < d at h₂
    have he := shift noise q u u
    rw [sub_self] at he
    rw [shift,he,Real.dist_eq] at h₂
    exact h₂.le.trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
      (Finset.sum_nonneg h₀)))
  rw [dist_pi_lt_iff ht] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  rw [Real.dist_eq] at hi
  have hl := (le_min (min_le_left (1:ℝ) δ) (not_lt.mp hi)).trans
    (Finset.single_le_sum h₀ (Finset.mem_univ i))
  have h₂ := (abs_sub _ _).trans ((add_le_add ((smooth_test noise hq).2 v)
    ((smooth_test noise hq).2 u)).trans_eq one_add_one_eq_two)
  exact h₂.trans ((le_of_eq (div_mul_cancel₀ 2 ht.ne').symm).trans
    ((mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2/t)).trans
      (le_add_of_nonneg_left hd.le)))

theorem compare (hn : noise.toMeasure ≪ volume) (m : ℕ) (hd : 0 < d) :
    ∃ e : ℝ, 0 < e ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (M : Measure Ω)
      [IsProbabilityMeasure M] {X Y : Ω → Fin m → ℝ}, Measurable X → Measurable Y →
      (∀ i, (∫ σ, cost (X σ i) (Y σ i) ∂M) < e) →
      ∀ q : (Fin m → ℝ) → ℝ, Test q 1 →
        (∫ σ, |Report.smooth noise q (X σ) - Report.smooth noise q (Y σ)| ∂M) ≤ d := by
  obtain ⟨B,hB,h⟩ := modulus hn m (half_pos hd)
  let e := d/2 / B / ((m:ℝ) + 1)
  have he : 0 < e := by unfold e; positivity
  refine ⟨e,he,?_⟩
  intro Ω _ M _ X Y hX hY he' q hq
  let D (i : Fin m) (σ : Ω) := cost (X σ i) (Y σ i)
  have hi (i : Fin m) (_ : i ∈ Finset.univ) : Integrable (D i) M :=
    integrable_cost _ ((measurable_pi_apply _).comp hX) ((measurable_pi_apply _).comp hY)
  have hc := smooth_test noise hq
  have hv := ((hc.comp hX).integrable M).sub ((hc.comp hY).integrable M)
  have ht := (integrable_finsetSum _ hi).const_mul B
  refine (integral_mono hv.abs ((integrable_const (d/2)).fun_add ht)
    (fun σ => h q hq (X σ) (Y σ))).trans ?_
  rw [integral_add (integrable_const _) ht,integral_const_mul,integral_finsetSum _ hi,
    integral_const,probReal_univ,one_smul]
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (he' i).le)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  have hl := hu.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) he.le)
  have heq : B * (((m:ℝ)+1)*e) = d/2 := by
    unfold e
    field_simp
  exact (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hl hB.le).trans_eq heq)).trans_eq
    (add_halves d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Prediction
end
