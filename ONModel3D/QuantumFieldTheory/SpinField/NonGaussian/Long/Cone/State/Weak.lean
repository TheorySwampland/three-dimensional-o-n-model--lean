module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Law

/-! Extract a finite limit law of the clocks along an ultrafilter. The limit has the prescribed moments and the survival reading converges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State

open MeasureTheory Filter Set BoundedContinuousFunction
open scoped ENNReal NNReal Topology

variable {μ : ℕ → Measure ℝ} {L : ℕ → ℝ} {𝒰 : Ultrafilter ℕ} {i : ℕ}

/-- A second moment controls the mass outside every bounded interval. -/
theorem outer_mass [IsFiniteMeasure (μ i)] (hi : Integrable (fun t => t^2) (μ i)) {C : ℝ}
    (hC : (∫ t, t^2 ∂μ i) ≤ C) (n : ℕ) :
    μ i (Metric.closedBall 0 ((n:ℝ)+1))ᶜ ≤ ENNReal.ofReal (C/((n:ℝ)+1)^2) := by
  have hp : 0 < ((n:ℝ)+1)^2 := by positivity
  have h := mul_meas_ge_le_integral_of_nonneg (μ := μ i) (.of_forall fun t => sq_nonneg t) hi
    (((n:ℝ)+1)^2)
  have hm : (μ i).real {t | ((n:ℝ)+1)^2 ≤ t^2} ≤ C/((n:ℝ)+1)^2 := by
    rw [le_div_iff₀' hp]
    exact h.trans hC
  refine le_trans (measure_mono fun t ht => ?_)
    ((ENNReal.ofReal_le_ofReal hm).trans' (ofReal_measureReal).ge)
  rw [mem_compl_iff,mem_closedBall_zero_iff,not_le,Real.norm_eq_abs] at ht
  rw [mem_ofPred_eq,← sq_abs t]
  exact pow_le_pow_left₀ (by positivity) ht.le 2

theorem limit_law [∀ i, IsFiniteMeasure (μ i)] (h0 : ∀ i, μ i (Iio 0) = 0)
    (hi : ∀ i j, Integrable (fun t => t^j) (μ i))
    (hL : ∀ j, Tendsto (fun i => ∫ t, t^j ∂μ i) 𝒰 (𝓝 (L j))) :
    ∃ ρ : Measure ℝ, IsFiniteMeasure ρ ∧ ρ (Iio 0) = 0 ∧
      (∀ j, Integrable (fun t => t^j) ρ ∧ (∫ t, t^j ∂ρ) = L j) ∧
      Tendsto (fun i => ∫ t, Real.exp (-t) ∂μ i) 𝒰 (𝓝 (∫ t, Real.exp (-t) ∂ρ)) := by
  let m : ℕ → FiniteMeasure ℝ := fun i => ⟨μ i,inferInstance⟩
  let C := |L 0| + 1
  let D := |L 2| + 1
  let u : ℕ → ℝ≥0 := fun n => (D/((n:ℝ)+1)^2).toNNReal
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_mul D
    have h' := (continuous_real_toNNReal.tendsto _).comp h
    simpa [Function.comp_def,u,div_eq_mul_inv] using h'
  have hc := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le (E := ℝ)
    (K := fun n : ℕ => Metric.closedBall 0 ((n:ℝ)+1)) C.toNNReal hu
    (fun n => isCompact_closedBall 0 _) (.inl inferInstance)
  have hm : ∀ᶠ i in (𝒰 : Filter ℕ), m i ∈ {μ : FiniteMeasure ℝ | μ.mass ≤ C.toNNReal ∧
      ∀ n : ℕ, μ (Metric.closedBall 0 ((n:ℝ)+1))ᶜ ≤ u n} := by
    filter_upwards [(hL 0).eventually (ge_mem_nhds
      (show L 0 < C from (le_abs_self _).trans_lt (lt_add_one _))),
      (hL 2).eventually (ge_mem_nhds
      (show L 2 < D from (le_abs_self _).trans_lt (lt_add_one _)))] with i h₀ h₂
    constructor
    · rw [← ENNReal.coe_le_coe,FiniteMeasure.ennreal_mass]
      simp only [pow_zero,integral_const,smul_eq_mul,mul_one] at h₀
      exact (ofReal_measureReal (μ := μ i) (s := univ)).ge.trans (ENNReal.ofReal_le_ofReal h₀)
    intro n
    rw [← ENNReal.coe_le_coe,FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact outer_mass (hi i 2) h₂ n
  obtain ⟨r,-,hr⟩ := hc.ultrafilter_le_nhds' (𝒰.map m) hm
  have ht : Tendsto m 𝒰 (𝓝 r) := hr
  have hb := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp ht
  have hzero : (r : Measure ℝ) (Iio 0) = 0 := by
    let f : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun t => max 0 (min (-t) 1)) (by fun_prop) 1 fun t => by
      rw [Real.norm_of_nonneg (le_max_left ..)]
      exact max_le zero_le_one (min_le_right ..)
    have hz (i : ℕ) : (∫ t, f t ∂(m i : Measure ℝ)) = 0 := by
      refine integral_eq_zero_of_ae ((nonneg_ae (h0 i)).mono fun t ht => ?_)
      exact max_eq_left ((min_le_left ..).trans (neg_nonpos.mpr ht))
    have hh := tendsto_nhds_unique (hb f) ((tendsto_const_nhds (x := (0:ℝ))).congr fun i => (hz i).symm)
    have ha := (integral_eq_zero_iff_of_nonneg (fun t => le_max_left (0:ℝ) _) (f.integrable _)).mp hh
    have hs : Iio 0 ⊆ {t | ¬f t = (0 : ℝ → ℝ) t} := by
      intro t ht
      have h' : 0 < f t := lt_max_of_lt_right (lt_min (neg_pos.mpr ht) one_pos)
      exact h'.ne'
    exact measure_mono_null hs (ae_iff.mp ha)
  refine ⟨r,inferInstance,hzero,moments_pass hzero fun j R hR => ?_,?_⟩
  · have hcut := hb (cut j R)
    constructor
    · refine le_of_tendsto_of_tendsto ((hL j).sub ((hL (j*2)).div_const R)) hcut ?_
      exact .of_forall fun i => (cut_reading (h0 i) (hi i) hR).1
    exact le_of_tendsto_of_tendsto hcut (hL j) (.of_forall fun i => (cut_reading (h0 i) (hi i) hR).2)
  let e : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun t => Real.exp (-max t 0)) (by fun_prop) 1 fun t => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right ..))
  have he {ρ : Measure ℝ} (h : ∀ᵐ t ∂ρ, 0 ≤ t) : (∫ t, e t ∂ρ) = ∫ t, Real.exp (-t) ∂ρ :=
    integral_congr_ae (h.mono fun t ht => by
      change Real.exp (-max t 0) = _
      rw [max_eq_left ht])
  rw [← he (nonneg_ae (μ := fun _ => (r : Measure ℝ)) (i := 0) hzero)]
  exact (hb e).congr fun i => he (nonneg_ae (h0 i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State
end
