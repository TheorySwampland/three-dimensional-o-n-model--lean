module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Cut

/-! The separation of functions with exponential moments from the bounded form, by one cut of
every factor, lemma 4 of research/phase-diagram/work/deficit-merge.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant

open MeasureTheory Finset Function

variable {Ω ι : Type} [DecidableEq ι]

theorem prod_elim_le {C : Finset (Option ι)} {T : ℝ} (hT : 1 ≤ T) {H : ι → ℝ}
    (hH : ∀ k, some k ∈ C → 0 < H k) : ∏ k ∈ C, k.elim T H ≤ T * mass H C := by
  by_cases hn : none ∈ C
  · rw [mass, ← mul_prod_erase C (fun k => k.elim T H) hn, ← mul_prod_erase C (fun k => k.elim 1 H) hn,
      Option.elim_none, Option.elim_none, one_mul]
    refine le_of_eq (congrArg _ (prod_congr rfl fun k hk => ?_))
    cases k with
    | none => exact absurd rfl (ne_of_mem_erase hk)
    | some l => rfl
  · refine le_trans (le_of_eq (prod_congr rfl fun k hk => ?_))
      (le_mul_of_one_le_left (mass_pos hH).le hT)
    cases k with
    | none => exact absurd hk hn
    | some l => rfl

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {move : Site → Ω → Ω}

/-- Lemma 4. The bounded form of the separation gives the form for exponential moments. -/
theorem separate_test (hm : ∀ z, MeasurePreserving (move z) μ μ) {θ : Site →₀ ℝ} {Λ : ℝ}
    (hΛ : ∑ z ∈ θ.support, |θ z| ≤ Λ) {home : Option ι → MeasurableSpace Ω} {i : ι}
    {C : Finset (Option ι)} (hi : some i ∉ C) {F : Ω → ℝ} {G : Option ι → Ω → ℝ} (hF : Tame F)
    (hFm : Measurable[home (some i)] F) (hG : ∀ k, Tame (G k))
    (hGm : ∀ k ∈ C, Measurable[home k] (G k)) {H₀ : ℝ} {H : ι → ℝ}
    (h0 : 0 < H₀) (hH : ∀ k, some k ∈ C → 0 < H k) (mF : Mom μ H₀ F)
    (mG : ∀ k, some k ∈ C → Mom μ (H k) (G (some k))) {D k : ℕ} {τ g : ℝ}
    (hD : 2 * (#C + 1) ≤ D) (hτ : 1 ≤ τ) (hk : (1 + k) * D * 3 ≤ τ) (hg : 0 < g)
    (hZ : Pairs μ ι D (G none)) {T η : ℝ} (hT1 : 1 ≤ T) (hη : 0 < η) (het : η * T = √g)
    (htail : ∫ ω, |G none ω - clip T (G none) ω| ∂μ ≤ √g)
    (hsep : ∀ (F' : Ω → ℝ) (A : ℝ), Measurable[home (some i)] F' → (∀ ω, |F' ω| ≤ A) →
      ∀ (G' : Option ι → Ω → ℝ) (B : Option ι → ℝ), (∀ k ∈ C, Measurable[home k] (G' k)) →
        (∀ k ∈ C, 0 ≤ B k) → (∀ k ∈ C, ∀ ω, |G' k ω| ≤ B k) →
          |∫ ω, (F' ω - avg move θ F' ω) * ∏ k ∈ C, G' k ω ∂μ| ≤ η * (A * ∏ k ∈ C, B k)) :
    |∫ ω, (F ω - avg move θ F ω) * ∏ k ∈ C, G k ω ∂μ| ≤
      (1 + Λ) * (4 * D) ^ D * (Real.exp (-k/2) + √g * τ ^ D) * (H₀ * mass H C) := by
  set e := Real.exp (-k/2) with he
  have he0 : 0 < e := Real.exp_pos _
  have hτ0 : 0 < τ := by linarith
  have hD2 : 2 ≤ D := by omega
  have hD1 : (1:ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have hD0 : (0:ℝ) < D := by linarith
  have hΛ0 : 0 ≤ Λ := (sum_nonneg fun _ _ => abs_nonneg _).trans hΛ
  have hmm (z) := (hm z).measurable
  have m0 : 0 < mass H C := mass_pos hH
  set F₁ := clip (τ * H₀) F
  have tF₁ : Tame F₁ := hF.clip _
  have bF₁ (ω : Ω) : |F₁ ω| ≤ τ * H₀ := abs_clip_le_cut (by positivity) F ω
  set Y' : Ω → ℝ := fun ω => F₁ ω - avg move θ F₁ ω
  have tY' : Tame Y' := tF₁.sub (tF₁.avg hmm θ)
  have bY' (ω : Ω) : |Y' ω| ≤ (1 + Λ) * (τ * H₀) := by
    refine (abs_sub _ _).trans ?_
    have h1 := abs_avg_le move θ bF₁ ω
    have h2 := mul_le_mul_of_nonneg_right hΛ (by positivity : 0 ≤ τ * H₀)
    linarith [bF₁ ω]
  have sY : Size μ D ((1 + Λ) * (D * H₀)) Y' :=
    Size.sub_avg tF₁ hm hΛ (by positivity) ((mF.clip hF (by positivity)).size tF₁ h0.le hD2)
  have sd : Size μ D ((1 + Λ) * (2 * D * H₀ * e))
      fun ω => (F ω - avg move θ F ω) - Y' ω := by
    have := Size.sub_avg (hF.sub tF₁) hm hΛ (by positivity) (mF.excess hF h0 hD2 hk)
    rw [avg_sub] at this
    refine (congrArg (Size μ D _) (funext fun ω => ?_)).mp this
    simp only [Y']; ring
  have cut := separate_cut_test hi (hF.sub (hF.avg hmm θ)) tY' hG (by positivity) (by positivity) he0
    hτ0.le hH mG hZ hD hk he sY sd
  set G₁ : Option ι → Ω → ℝ := fun k => k.elim (G none) fun l => clip (τ * H l) (G (some l))
  have hT := zero_lt_one.trans_le hT1
  let G₂ : Option ι → Ω → ℝ := fun k => k.elim (clip T (G none)) fun l => clip (τ * H l) (G (some l))
  have t1 (k) : Tame (G₁ k) := by
    cases k with
    | none => exact hG none
    | some l => exact (hG _).clip _
  have t2 (k) : Tame (G₂ k) := by
    cases k with
    | none => exact (hG none).clip _
    | some l => exact (hG _).clip _
  have hH' (l) (hl : some l ∈ C) : 0 < τ * H l := mul_pos hτ0 (hH l hl)
  have b2 (k) (hk : k ∈ C) (ω : Ω) : |G₂ k ω| ≤ k.elim T fun l => τ * H l := by
    cases k with
    | none => exact abs_clip_le_cut hT.le _ ω
    | some l => exact abs_clip_le_cut (hH' l hk).le _ ω
  have mτ : mass (fun l => τ * H l) C ≤ τ ^ #C * mass H C := mass_scale_le hτ hH
  have mτ0 : 0 < mass (fun l => τ * H l) C := mass_pos hH'
  -- the bounded part
  have main : |∫ ω, Y' ω * ∏ k ∈ C, G₂ k ω ∂μ| ≤ √g * (τ * H₀) * mass (fun l => τ * H l) C := by
    refine (hsep F₁ (τ * H₀) (clip_measurable hFm _) bF₁ G₂ (fun k => k.elim T fun l => τ * H l)
      (fun k hk => ?_) (fun k hk => ?_) b2).trans ?_
    · cases k with
      | none => exact clip_measurable (hGm none hk) _
      | some l => exact clip_measurable (hGm _ hk) _
    · cases k with
      | none => exact hT.le
      | some l => exact (hH' l hk).le
    · calc _ ≤ η * (τ * H₀ * (T * mass (fun l => τ * H l) C)) := by
            have := prod_elim_le hT1 hH'
            gcongr
        _ = _ := by rw [← het]; ring
  -- the cut of the insertion
  have point (ω : Ω) : |∏ k ∈ C, G₁ k ω - ∏ k ∈ C, G₂ k ω| ≤
      |G none ω - clip T (G none) ω| * mass (fun l => τ * H l) C := by
    by_cases hn : none ∈ C
    · have h1 : ∏ k ∈ C.erase none, G₂ k ω = ∏ k ∈ C.erase none, G₁ k ω :=
        prod_congr rfl fun k hk => by
          cases k with
          | none => exact absurd rfl (ne_of_mem_erase hk)
          | some l => rfl
      rw [← mul_prod_erase C (fun k => G₁ k ω) hn, ← mul_prod_erase C (fun k => G₂ k ω) hn, h1,
        ← sub_mul, abs_mul, abs_prod, mass, ← mul_prod_erase C (fun k => k.elim 1 _) hn,
        Option.elim_none, one_mul]
      refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k hk => ?_)
        (abs_nonneg _)
      cases k with
      | none => exact absurd rfl (ne_of_mem_erase hk)
      | some l => exact abs_clip_le_cut (hH' l (mem_of_mem_erase hk)).le _ ω
    · rw [prod_congr rfl fun k hk => ?_, sub_self, abs_zero]
      · positivity
      · cases k with
        | none => exact absurd hk hn
        | some l => rfl
  have last : |(∫ ω, Y' ω * ∏ k ∈ C, G₁ k ω ∂μ) - ∫ ω, Y' ω * ∏ k ∈ C, G₂ k ω ∂μ| ≤
      (1 + Λ) * (τ * H₀) * (√g * mass (fun l => τ * H l) C) := by
    have p1 : Tame fun ω => ∏ k ∈ C, G₁ k ω := Tame.prod C fun k _ => t1 k
    have p2 : Tame fun ω => ∏ k ∈ C, G₂ k ω := Tame.prod C fun k _ => t2 k
    have t3 : Tame fun ω => |G none ω - clip T (G none) ω| := ((hG none).sub ((hG none).clip T)).abs
    rw [← integral_sub (tY'.mul p1).integrable (tY'.mul p2).integrable]
    refine abs_integral_le_integral_abs.trans ((integral_mono
      ((tY'.mul p1).sub (tY'.mul p2)).abs.integrable (((Tame.const ((1 + Λ) * (τ * H₀))).mul
        (t3.mul (.const (mass (fun l => τ * H l) C))))).integrable fun ω => ?_).trans ?_)
    · change |Y' ω * _ - Y' ω * _| ≤ _
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (bY' ω) (point ω) (abs_nonneg _) (by positivity)
    · rw [integral_const_mul, integral_mul_const]
      have := htail
      gcongr
  -- the sum
  have hc : (#C:ℝ) + 1 ≤ D / 2 := by
    have : (2:ℝ) * (#C + 1) ≤ D := by exact_mod_cast hD
    linarith
  have q1 : (D:ℝ) ^ (#C + 2) ≤ D ^ D := pow_le_pow_right₀ hD1 (by omega)
  have q2 : τ ^ (#C + 1) ≤ τ ^ D := pow_le_pow_right₀ hτ (by omega)
  have q3 : (D:ℝ) ^ D ≤ (4 * D) ^ D := pow_le_pow_left₀ hD0.le (by linarith) D
  have q4 : (2:ℝ) ≤ (4 * D) ^ D :=
    (by linarith : (2:ℝ) ≤ 4 * D).trans (le_self_pow₀ (by linarith) (by omega))
  have w1 : ((1 + Λ) * (2 * D * H₀ * e) + #C * (2 * e * ((1 + Λ) * (D * H₀)))) *
      (D ^ #C * mass H C) ≤ (1 + Λ) * (4 * D) ^ D * e * (H₀ * mass H C) := by
    calc _ = (1 + Λ) * (2 * (#C + 1) * (D * D ^ #C)) * e * (H₀ * mass H C) := by ring
      _ ≤ (1 + Λ) * (D * (D * D ^ #C)) * e * (H₀ * mass H C) := by
          have : 2 * ((#C:ℝ) + 1) ≤ D := by linarith
          gcongr
      _ = (1 + Λ) * D ^ (#C + 2) * e * (H₀ * mass H C) := by ring
      _ ≤ _ := by have := q1.trans q3; gcongr
  have w2 : (1 + Λ) * (τ * H₀) * (√g * mass (fun l => τ * H l) C) +
      √g * (τ * H₀) * mass (fun l => τ * H l) C ≤
        (1 + Λ) * (4 * D) ^ D * (√g * τ ^ D) * (H₀ * mass H C) := by
    calc _ = (2 + Λ) * √g * (τ * H₀) * mass (fun l => τ * H l) C := by ring
      _ ≤ (2 + Λ) * √g * (τ * H₀) * (τ ^ #C * mass H C) := by gcongr
      _ = (2 + Λ) * √g * τ ^ (#C + 1) * (H₀ * mass H C) := by ring
      _ ≤ ((1 + Λ) * (4 * D) ^ D) * √g * τ ^ D * (H₀ * mass H C) := by
          have : 2 + Λ ≤ (1 + Λ) * (4 * D) ^ D := by nlinarith
          gcongr
      _ = _ := by ring
  have tri : |∫ ω, (F ω - avg move θ F ω) * ∏ k ∈ C, G k ω ∂μ| ≤ _ :=
    (abs_le.2 ⟨by linarith [(abs_le.1 cut).1, (abs_le.1 last).1, (abs_le.1 main).1],
      by linarith [(abs_le.1 cut).2, (abs_le.1 last).2, (abs_le.1 main).2]⟩ :
      _ ≤ ((1 + Λ) * (2 * D * H₀ * e) + #C * (2 * e * ((1 + Λ) * (D * H₀)))) *
        (D ^ #C * mass H C) + ((1 + Λ) * (τ * H₀) * (√g * mass (fun l => τ * H l) C) +
          √g * (τ * H₀) * mass (fun l => τ * H l) C))
  refine tri.trans ((add_le_add w1 w2).trans_eq ?_)
  ring

theorem separate (hm : ∀ z, MeasurePreserving (move z) μ μ) {θ : Site →₀ ℝ} {Λ : ℝ}
    (hΛ : ∑ z ∈ θ.support, |θ z| ≤ Λ) {home : Option ι → MeasurableSpace Ω} {i : ι}
    {C : Finset (Option ι)} (hi : some i ∉ C) {F : Ω → ℝ} {G : Option ι → Ω → ℝ} (hF : Tame F)
    (hFm : Measurable[home (some i)] F) (hG : ∀ k, Tame (G k))
    (hGm : ∀ k ∈ C, Measurable[home k] (G k)) (hZ : ∫ ω, G none ω ^ 2 ∂μ ≤ 1) {H₀ : ℝ} {H : ι → ℝ}
    (h0 : 0 < H₀) (hH : ∀ k, some k ∈ C → 0 < H k) (mF : Mom μ H₀ F)
    (mG : ∀ k, some k ∈ C → Mom μ (H k) (G (some k))) {D k : ℕ} {τ g : ℝ}
    (hD : 2 * (#C + 1) ≤ D) (hτ : 1 ≤ τ) (hk : (1 + k) * D * 3 ≤ τ) (hg : 0 < g) (hg1 : g ≤ 1)
    (hsep : ∀ (F' : Ω → ℝ) (A : ℝ), Measurable[home (some i)] F' → (∀ ω, |F' ω| ≤ A) →
      ∀ (G' : Option ι → Ω → ℝ) (B : Option ι → ℝ), (∀ k ∈ C, Measurable[home k] (G' k)) →
        (∀ k ∈ C, 0 ≤ B k) → (∀ k ∈ C, ∀ ω, |G' k ω| ≤ B k) →
          |∫ ω, (F' ω - avg move θ F' ω) * ∏ k ∈ C, G' k ω ∂μ| ≤ g * (A * ∏ k ∈ C, B k)) :
    |∫ ω, (F ω - avg move θ F ω) * ∏ k ∈ C, G k ω ∂μ| ≤
      (1 + Λ) * (4 * D) ^ D * (Real.exp (-k/2) + √g * τ ^ D) * (H₀ * mass H C) := by
  have hs : 0 < √g := Real.sqrt_pos.2 hg
  have hT : 1 ≤ (√g)⁻¹ := (one_le_inv₀ hs).2 (Real.sqrt_le_one.2 hg1)
  refine separate_test hm hΛ hi hF hFm hG hGm h0 hH mF mG hD hτ hk hg
    (pairs_of_square (hG none) hZ) hT hg ?_ ?_ hsep
  · rw [← div_eq_mul_inv, div_eq_iff hs.ne', Real.mul_self_sqrt hg.le]
  simpa using mean_excess_le (hG none) hZ (zero_lt_one.trans_le hT)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant
end
