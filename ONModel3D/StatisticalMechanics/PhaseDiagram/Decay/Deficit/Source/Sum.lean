module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Exponential

/-! The moments of the sums of the amplitudes with nonnegative weights grow linearly in the
order at the scale of the standard deviation, positive/distant.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j k l : Fin N}
  {S : Finset Site} {v : Site → ℝ} {t K : ℝ}

/-- The sum of the amplitudes with weights. -/
def ampSum (S : Finset Site) (v : Site → ℝ) (i j : Fin N) (σ : SpinConfiguration N) : ℝ :=
  ∑ x ∈ S, v x * amp i j x σ

/-- The variance of the sum of the amplitudes. -/
def ampForm (ν : ProbabilityMeasure (SpinConfiguration N)) (S : Finset Site) (v : Site → ℝ)
    (i j : Fin N) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, v x * v y * link ν.toMeasure (amp i j x) (amp i j y)

theorem ampSum_level (S : Finset Site) (v : Site → ℝ) (i j : Fin N) (σ : SpinConfiguration N) :
    ampSum S v i j σ = -level S v (2 * (∑ x ∈ S, v x) / N) i j σ := by
  have h : 2 * (∑ x ∈ S, v x) / N = ∑ x ∈ S, v x * (2 / N) := by
    rw [← Finset.sum_mul]
    ring
  rw [level, h, gram, gram, ampSum, ← Finset.sum_add_distrib, neg_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by unfold amp; ring

theorem continuous_ampSum (S : Finset Site) (v : Site → ℝ) (i j : Fin N) :
    Continuous (ampSum S v i j) := by
  rw [show ampSum S v i j = fun σ => -level S v (2 * (∑ x ∈ S, v x) / N) i j σ from
    funext (ampSum_level S v i j)]
  fun_prop

/-- The mean of the second harmonic is a multiple of the variance. -/
theorem gap_mean (h : Setting β ν i j) (S : Finset Site) (v : Site → ℝ) :
    ∫ σ, gapSquare S v i j σ ∂ν.toMeasure = 2 * N / (N - 2) * ampForm ν S v i j := by
  have hN : (3:ℝ) ≤ N := by exact_mod_cast h.lower
  have h2 : (N:ℝ) - 2 ≠ 0 := by linarith
  have hc (x y : Site) : Continuous fun σ : SpinConfiguration N =>
      (Growth.labels i j {x,x} {y,y} σ).re :=
    Complex.continuous_re.comp (Growth.Chain.continuous_labels i j _ _)
  have e (σ : SpinConfiguration N) : gapSquare S v i j σ =
      ∑ x ∈ S, ∑ y ∈ S, v x * v y * (Growth.labels i j {x,x} {y,y} σ).re := by
    have hp (k l k' l' : Fin N) : gram S v k l σ * gram S v k' l' σ = ∑ x ∈ S, ∑ y ∈ S, v x * v y *
        (((σ x).val k * (σ x).val l) * ((σ y).val k' * (σ y).val l')) := by
      simp only [gram, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have h1 : gapSquare S v i j σ = gram S v i i σ * gram S v i i σ -
        gram S v i i σ * gram S v j j σ - gram S v j j σ * gram S v i i σ +
          gram S v j j σ * gram S v j j σ + 4 * (gram S v i j σ * gram S v i j σ) := by
      unfold gapSquare; ring
    rw [h1, hp, hp, hp, hp, hp]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, label_re]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp only [e]
  have c1 (x y : Site) : Continuous fun σ : SpinConfiguration N =>
      v x * v y * (Growth.labels i j {x,x} {y,y} σ).re := continuous_const.mul (hc x y)
  have c2 (x : Site) : Continuous fun σ : SpinConfiguration N =>
      ∑ y ∈ S, v x * v y * (Growth.labels i j {x,x} {y,y} σ).re :=
    continuous_finsetSum _ fun y _ => c1 x y
  rw [mean_sum _ c2, ampForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mean_sum _ (c1 x), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, ← Growth.Chain.table_eq, Growth.table_double h.state.stationary,
    link_amp h.state h.ne]
  field_simp

theorem exists_move (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ π : Equiv.Perm (Fin N), π i = k ∧ π j = l := by
  let a := Equiv.swap i k j
  have ha : k ≠ a := by
    intro hk
    have h1 := congrArg (Equiv.swap i k) hk
    rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at h1
    exact hij h1
  exact ⟨Equiv.swap a l * Equiv.swap i k, by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha hkl], by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]⟩

theorem gap_other (hs : IsSpinSymmetric ν) (hij : i ≠ j) (hkl : k ≠ l) :
    ∫ σ, gapSquare S v k l σ ∂ν.toMeasure = ∫ σ, gapSquare S v i j σ ∂ν.toMeasure := by
  obtain ⟨π, rfl, rfl⟩ := exists_move hij hkl
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π.symm
  have hU (w : SpinSpace N) (c : Fin N) : U w c = w (π c) := by
    simp [U, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
  have h1 (a b : Fin N) (σ : SpinConfiguration N) :
      gram S v a b (rotate U σ) = gram S v (π a) (π b) σ :=
    Finset.sum_congr rfl fun x _ => by
      change v x * (U (σ x).val a * U (σ x).val b) = _
      rw [hU, hU]
  have := hs.integral_rotate U (continuous_gapSquare S v i j)
  simpa only [gapSquare, h1] using this

theorem trace_three (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hu : Finset.univ = ({i, j, k} : Finset (Fin N))) (σ : SpinConfiguration N) :
    gram S v i i σ + (gram S v j j σ + gram S v k k σ) = ∑ x ∈ S, v x := by
  have h := gram_trace S v σ
  rwa [hu, Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk] at h

theorem trace_four (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hil : i ≠ l) (hjl : j ≠ l)
    (hkl : k ≠ l) (hu : Finset.univ = ({i, j, k, l} : Finset (Fin N))) (σ : SpinConfiguration N) :
    gram S v i i σ + (gram S v j j σ + (gram S v k k σ + gram S v l l σ)) = ∑ x ∈ S, v x := by
  have h := gram_trace S v σ
  rwa [hu, Finset.sum_insert (by simp [hij, hik, hil]), Finset.sum_insert (by simp [hjk, hjl]),
    Finset.sum_pair hkl] at h

/-- The exponential moment of the absolute value. -/
theorem exp_abs_le (h : Setting β ν i j) (S : Finset Site) {v : Site → ℝ} (hv : ∀ x, 0 ≤ v x)
    (hK : 0 < K) (hK' : ∫ σ, gapSquare S v i j σ ∂ν.toMeasure ≤ K) :
    ∫ σ, Real.exp (1 / (16 * √K) * |ampSum S v i j σ|) ∂ν.toMeasure ≤ 4 := by
  have hs := spinSymmetric_of_isotropic h.state.isotropic
  set t := 1 / (16 * √K) with ht
  set c := 2 * (∑ x ∈ S, v x) / N with hc
  have hr : 0 < √K := Real.sqrt_pos.mpr hK
  have ht0 : 0 ≤ t := by positivity
  have h2 : 2 * t = 1 / (8 * √K) := by rw [ht]; field_simp; norm_num
  have ht1 : t ≤ 1 / (8 * √K) := by rw [← h2]; linarith
  have low {k l : Fin N} (hkl : k ≠ l) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / (8 * √K)) :
      ∫ σ, heat S v c s k l σ ∂ν.toMeasure ≤ 2 :=
    heat_le ⟨h.state, h.lower, h.upper, hkl⟩ S hv hK ((gap_other hs h.ne hkl).trans_le hK') hs0 hs1
  have up : ∃ F : SpinConfiguration N → ℝ, Continuous F ∧
      (∀ σ, Real.exp (-(t * level S v c i j σ)) ≤ F σ) ∧ ∫ σ, F σ ∂ν.toMeasure ≤ 2 := by
    have hN : N = 3 ∨ N = 4 := by
      have := h.lower
      have := h.upper
      rcases (show N.val = 3 ∨ N.val = 4 by omega) with h | h
      · exact .inl (PNat.eq h)
      · exact .inr (PNat.eq h)
    have hij := h.ne
    rcases hN with rfl | rfl
    · obtain ⟨k, h1, h2', h3⟩ : ∃ k : Fin (3 : ℕ+), i ≠ k ∧ j ≠ k ∧ Finset.univ = {i, j, k} := by
        clear * - hij
        revert i j
        decide
      refine ⟨fun σ => 1/2 * heat S v c (2 * t) i k σ + 1/2 * heat S v c (2 * t) j k σ,
        by fun_prop, fun σ => ?_, ?_⟩
      · have e : -(t * level S v c i j σ) = t * level S v c i k σ + t * level S v c j k σ := by
          have h4 := trace_three (S := S) (v := v) hij h1 h2' h3 σ
          simp only [level, hc, ← h4]
          norm_num
          ring
        rw [e, Real.exp_add]
        unfold heat
        beta_reduce
        rw [show 2 * t * level S v c i k σ = t * level S v c i k σ + t * level S v c i k σ by ring,
          show 2 * t * level S v c j k σ = t * level S v c j k σ + t * level S v c j k σ by ring,
          Real.exp_add, Real.exp_add]
        nlinarith [sq_nonneg (Real.exp (t * level S v c i k σ) - Real.exp (t * level S v c j k σ))]
      · rw [mean_add (by fun_prop) (by fun_prop), integral_const_mul, integral_const_mul]
        linarith [low h1 (by positivity : 0 ≤ 2 * t) h2.le, low h2' (by positivity : 0 ≤ 2 * t) h2.le]
    · obtain ⟨k, l, h1, h2', h3, h4, h5, h6⟩ : ∃ k l : Fin (4 : ℕ+), i ≠ k ∧ j ≠ k ∧ i ≠ l ∧
          j ≠ l ∧ k ≠ l ∧ Finset.univ = {i, j, k, l} := by
        clear * - hij
        revert i j
        decide
      refine ⟨heat S v c t k l, by fun_prop, fun σ => le_of_eq ?_, low h5 ht0 ht1⟩
      unfold heat
      congr 1
      have h7 := trace_four (S := S) (v := v) hij h1 h2' h3 h4 h5 h6 σ
      simp only [level, hc, ← h7]
      norm_num
      ring
  obtain ⟨F, cF, hF, hF'⟩ := up
  have h3 := low h.ne ht0 ht1
  have ca := (continuous_ampSum S v i j).abs
  calc _ ≤ ∫ σ, (heat S v c t i j σ + F σ) ∂ν.toMeasure := by
        refine integral_mono (integrable ν (by fun_prop)) (integrable ν (by fun_prop)) fun σ => ?_
        beta_reduce
        have h4 := (heat_pos (S := S) (v := v) (c := c) (t := t) (i := i) (j := j) σ).le
        have h5 := (Real.exp_pos (-(t * level S v c i j σ))).le
        rw [ampSum_level, abs_neg]
        rcases abs_cases (level S v c i j σ) with ⟨h6, -⟩ | ⟨h6, -⟩ <;> rw [h6]
        · change heat S v c t i j σ ≤ _
          linarith [hF σ]
        · rw [mul_neg]
          linarith [hF σ]
    _ = (∫ σ, heat S v c t i j σ ∂ν.toMeasure) + ∫ σ, F σ ∂ν.toMeasure :=
        mean_add (by fun_prop) cF
    _ ≤ 4 := by linarith

/-- positive/distant.md (2) for integer orders. -/
theorem amp_moment (h : Setting β ν i j) (S : Finset Site) {v : Site → ℝ} (hv : ∀ x, 0 ≤ v x)
    {p : ℕ} (hp : 1 ≤ p) : ∫ σ, |ampSum S v i j σ| ^ p ∂ν.toMeasure ≤
      (160 * p * √(ampForm ν S v i j)) ^ p := by
  have hN : (3:ℝ) ≤ N := by exact_mod_cast h.lower
  set E := ∫ σ, gapSquare S v i j σ ∂ν.toMeasure with hE
  have hE0 : 0 ≤ E := integral_nonneg fun σ => gapSquare_nonneg σ
  have hm := gap_mean h S v
  have hV : 0 ≤ ampForm ν S v i j := by
    have h1 : 0 < 2 * (N:ℝ) / (N - 2) := div_pos (by linarith) (by linarith)
    rw [← hE] at hm
    rw [hm] at hE0
    exact nonneg_of_mul_nonneg_right hE0 h1
  have hE6 : E ≤ 6 * ampForm ν S v i j := by
    rw [hE, hm]
    refine mul_le_mul_of_nonneg_right ?_ hV
    rw [div_le_iff₀ (by linarith)]
    linarith
  have ca := (continuous_ampSum S v i j).abs
  have key (K : ℝ) (hK : 0 < K) (hEK : E ≤ K) :
      ∫ σ, |ampSum S v i j σ| ^ p ∂ν.toMeasure ≤ (64 * p * √K) ^ p := by
    have hr : 0 < √K := Real.sqrt_pos.mpr hK
    have h1 := exp_abs_le h S hv hK hEK
    have hf : (p.factorial : ℝ) ≤ (p:ℝ) ^ p := by exact_mod_cast Nat.factorial_le_pow p
    have h4 : (4:ℝ) ≤ 4 ^ p := le_self_pow₀ (by norm_num) (by omega)
    calc _ ≤ ∫ σ, (p.factorial * (16 * √K) ^ p) *
          Real.exp (1 / (16 * √K) * |ampSum S v i j σ|) ∂ν.toMeasure := by
          refine integral_mono (integrable ν (by fun_prop)) (integrable ν (by fun_prop)) fun σ => ?_
          have h2 := Real.pow_div_factorial_le_exp (1 / (16 * √K) * |ampSum S v i j σ|)
            (by positivity) p
          rw [div_le_iff₀ (by positivity), mul_pow, one_div, inv_pow, inv_mul_eq_div,
            div_le_iff₀ (by positivity)] at h2
          simp only [one_div]
          linarith
      _ ≤ (p.factorial * (16 * √K) ^ p) * 4 := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ((p:ℝ) ^ p * (16 * √K) ^ p) * 4 ^ p := by gcongr
      _ = _ := by rw [← mul_pow, ← mul_pow]; congr 1; ring
  have hlim : Filter.Tendsto (fun ε : ℝ => (64 * p * √(6 * ampForm ν S v i j + ε)) ^ p)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((64 * p * √(6 * ampForm ν S v i j + 0)) ^ p)) := by
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact (by fun_prop : Continuous fun ε : ℝ =>
      (64 * p * √(6 * ampForm ν S v i j + ε)) ^ p).tendsto 0
  have h1 := ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε =>
    key _ (add_pos_of_nonneg_of_pos (by positivity) hε) (hE6.trans (le_add_of_nonneg_right (le_of_lt hε))))
  refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ p)
  rw [add_zero, Real.sqrt_mul (by norm_num)]
  have h6 : √6 ≤ 5/2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  calc 64 * p * (√6 * √(ampForm ν S v i j)) ≤ 64 * p * (5/2 * √(ampForm ν S v i j)) := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
