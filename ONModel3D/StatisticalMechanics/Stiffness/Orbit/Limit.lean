module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Control

/-! Random positive paths with exact invariance at every scale, locally uniform
fourth moments and means that converge to `exp (-a s²/2)`. The product of the
values at `s` and `-s` converges to the constant `exp (-2 a s²)` in
probability, continuity/orbit-score.md, section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction

variable {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {Q : ι → Ω → Path} {Θ : ι → ℕ → Ω → ℝ} {B : ℕ → ℝ}


theorem IsControlled.exists_limit (h : IsControlled ν Q Θ B) (u : Ultrafilter ι) :
    ∃ P : ProbabilityMeasure Path, Tendsto (fun i => pathLaw ν (h.measurable i)) u (𝓝 P) := by
  have ht := isTight_pathLaw h.measurable (fun i j => (h.first i j).1)
    (fun i j ω => zero_le_one.trans (h.one_le i j ω)) (fun i j => (h.first i j).2) h.upper h.lipschitz
  have hc := isCompact_closure_of_isTightMeasureSet ht
  obtain ⟨P, -, hP⟩ := hc.ultrafilter_le_nhds' (u.map fun i => pathLaw ν (h.measurable i))
    (Ultrafilter.mem_map.mpr (Filter.univ_mem' fun i => subset_closure (mem_range_self i)))
  exact ⟨P, hP⟩

/-- No limit law charges paths with a zero. -/
theorem IsControlled.limit_pos (h : IsControlled ν Q Θ B) {l : Filter ι} [NeBot l]
    {P : ProbabilityMeasure Path}
    (hP : Tendsto (fun i => pathLaw ν (h.measurable i)) l (𝓝 P)) :
    ∀ᵐ q ∂P.toMeasure, ∀ t, 0 < q t := by
  let G (j : ℕ) (δ : ℝ) : Set Path := ⋃ t ∈ {t : ℝ | |t| ≤ j}, {q : Path | q t < δ}
  have hG (j : ℕ) (δ : ℝ) : IsOpen (G j δ) := isOpen_biUnion fun t _ =>
    isOpen_lt (by fun_prop) continuous_const
  have h1 (j : ℕ) {δ : ℝ} (hδ : 0 < δ) : P.toMeasure (G j δ) ≤ ENNReal.ofReal (δ * B j) := by
    refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hP (hG j δ)).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨i, hi⟩ := hb.exists
    refine hi.trans ?_
    change (ν.map (Q i)) (G j δ) ≤ _
    rw [Measure.map_apply (h.measurable i) (hG j δ).measurableSet]
    have h2 : Q i ⁻¹' G j δ ⊆ {ω | δ⁻¹ ≤ Θ i j ω} := by
      intro ω hω
      simp only [G, mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop] at hω
      obtain ⟨t, ht, h3⟩ := hω
      have h4 := h.lower i j ω t ht
      have h5 := h.one_le i j ω
      rw [mem_ofPred_eq, inv_le_iff_one_le_mul₀ hδ]
      exact h4.trans (mul_le_mul_of_nonneg_left h3.le (by linarith))
    refine (measure_mono h2).trans ?_
    have h3 := mul_meas_ge_le_integral_of_nonneg (ae_of_all ν fun ω =>
      zero_le_one.trans (h.one_le i j ω)) (h.first i j).1 δ⁻¹
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_le_iff₀ hδ] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (h.first i j).2 hδ.le)
  have h2 (j : ℕ) : P.toMeasure {q : Path | ∃ t : ℝ, |t| ≤ j ∧ q t ≤ 0} = 0 := by
    have h3 : Tendsto (fun δ : ℝ => ENNReal.ofReal (δ * B j)) (𝓝[>] 0) (𝓝 0) := by
      have h4 : Continuous fun δ : ℝ => ENNReal.ofReal (δ * B j) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using (h4.tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_antisymm (ge_of_tendsto h3 ?_) (zero_le)
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    refine (measure_mono ?_).trans (h1 j hδ)
    rintro q ⟨t, ht, hq⟩
    simp only [G, mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨t, ht, hq.trans_lt hδ⟩
  filter_upwards [ae_all_iff.mpr fun j => measure_eq_zero_iff_ae_notMem.mp (h2 j)] with q hq t
  by_contra hn
  exact hq ⌈|t|⌉₊ ⟨t, Nat.le_ceil _, not_lt.mp hn⟩

/-- Every limit law is an orbit law. -/
theorem IsControlled.limit_law (h : IsControlled ν Q Θ B) {l : Filter ι} [NeBot l]
    {P : ProbabilityMeasure Path} (hP : Tendsto (fun i => pathLaw ν (h.measurable i)) l (𝓝 P))
    {a : ℝ} (hinv : ∀ i s (Ψ : Path →ᵇ ℝ),
      ∫ ω, Q i ω s ^ 2 * Ψ (rebase s (Q i ω)) ∂ν = ∫ ω, Ψ (Q i ω) ∂ν)
    (hm : ∀ s, Tendsto (fun i => ∫ ω, Q i ω s ∂ν) l (𝓝 (Real.exp (-(a * s ^ 2) / 2)))) :
    IsOrbitLaw a P.toMeasure := by
  have hs (s : ℝ) : Continuous fun q : Path => q s := by fun_prop
  have hΘ (i : ι) (j : ℕ) (ω : Ω) : Θ i j ω ^ 2 ≤ Θ i j ω ^ 4 :=
    pow_le_pow_right₀ (h.one_le i j ω) (by norm_num)
  have hup (i : ι) (ω : Ω) (s : ℝ) : Q i ω s ^ 2 ≤ Θ i ⌈|s|⌉₊ ω ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.upper i _ ω s (Nat.le_ceil _)) 2
  have hsecond (s : ℝ) := h.second (hs s) (C := 1) ⌈|s|⌉₊
    (fun i ω => by rw [one_mul]; exact (hup i ω s).trans (hΘ i _ ω)) zero_le_one
  have hlim (s : ℝ) := tendsto_integral_of_sq hP (hs s) (fun i => (hsecond s i).1)
    fun i => (hsecond s i).2
  refine ⟨?_, h.limit_pos hP, fun s Ψ => ?_, fun s => ?_, ?_⟩
  · have hF : Continuous fun q : Path => |q 0 - 1| := by fun_prop
    have h1 := h.second hF (C := 0) 0 (fun i ω => by simp [h.start i ω]) le_rfl
    have h2 := (integral_sq_le_of_tendsto hP hF (fun i => (h1 i).1) fun i => (h1 i).2)
    have h3 := le_antisymm (h2.2.trans (zero_mul _).le) (integral_nonneg fun q => sq_nonneg _)
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun q => sq_nonneg _) h2.1).mp h3] with q hq
    have h4 := pow_eq_zero_iff two_ne_zero |>.mp hq
    exact sub_eq_zero.mp (abs_eq_zero.mp h4)
  · have hF := continuous_weighted s Ψ
    have h1 := h.second hF (C := ‖Ψ‖ ^ 2) ⌈|s|⌉₊ (fun i ω => by
      rw [mul_pow, mul_comm (‖Ψ‖ ^ 2)]
      have h2 := pow_le_pow_left₀ (sq_nonneg _) (hup i ω s) 2
      rw [← pow_mul (Θ i ⌈|s|⌉₊ ω)] at h2
      refine mul_le_mul h2 ?_ (sq_nonneg _) (by positivity)
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (Ψ.norm_coe_le_norm _) 2) (sq_nonneg _)
    have h2 := tendsto_integral_of_sq hP hF (fun i => (h1 i).1) fun i => (h1 i).2
    have h3 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP Ψ
    refine tendsto_nhds_unique h2 (h3.congr fun i => ?_)
    rw [h.integral_law i Ψ.continuous, h.integral_law i hF, hinv]
  · refine tendsto_nhds_unique (hlim s) ((hm s).congr fun i => ?_)
    rw [h.integral_law i (hs s)]
  · have h1 := h.second continuous_peak (C := 1) 1 (fun i ω => by
      rw [one_mul]
      refine le_trans ?_ (hΘ i 1 ω)
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine (ContinuousMap.norm_le _ (zero_le_one.trans (h.one_le i 1 ω))).mpr fun t => ?_
      refine h.upper i 1 ω t ?_
      rw [abs_of_nonneg t.2.1]
      exact_mod_cast t.2.2) zero_le_one
    have h2 := (integral_sq_le_of_tendsto hP continuous_peak (fun i => (h1 i).1)
      fun i => (h1 i).2).1
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top

/-- The values at two opposite times have a constant product in the limit. -/
theorem IsControlled.tendsto_pair (h : IsControlled ν Q Θ B) {l : Filter ι}
    {a : ℝ} (ha : 0 ≤ a) (hinv : ∀ i s (Ψ : Path →ᵇ ℝ),
      ∫ ω, Q i ω s ^ 2 * Ψ (rebase s (Q i ω)) ∂ν = ∫ ω, Ψ (Q i ω) ∂ν)
    (hm : ∀ s, Tendsto (fun i => ∫ ω, Q i ω s ∂ν) l (𝓝 (Real.exp (-(a * s ^ 2) / 2)))) (s : ℝ) :
    Tendsto (fun i => ∫ ω, min 1 |Q i ω s * Q i ω (-s) - Real.exp (-(2 * a * s ^ 2))| ∂ν) l (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro u hu
  obtain ⟨P, hP⟩ := h.exists_limit u
  have hL := h.limit_law hP hinv fun s => (hm s).mono_left hu
  let F : Path →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun q => min 1 |q s * q (-s) - Real.exp (-(2 * a * s ^ 2))|) (by fun_prop) 1 fun q => by
      rw [Real.norm_of_nonneg (le_min zero_le_one (abs_nonneg _))]
      exact min_le_left _ _
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP F
  have h2 : ∫ q, F q ∂P.toMeasure = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [hL.pair ha s] with q hq
    change min 1 |q s * q (-s) - Real.exp (-(2 * a * s ^ 2))| = 0
    rw [hq, sub_self, abs_zero, min_eq_right zero_le_one]
  rw [h2] at h1
  exact h1.congr fun i => h.integral_law i F.continuous

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
