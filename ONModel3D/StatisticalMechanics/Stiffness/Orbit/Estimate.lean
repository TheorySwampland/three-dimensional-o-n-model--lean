module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Near

/-! A uniform modulus for the slope of a conditional mean. If the conditional mean
is close in mean to an observable with nearly constant slope, then its slope is
close to that constant in probability. The modulus depends only on the moment
bounds, continuity/orbit-score.md, section 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory ProbabilityTheory Set

variable {Ω : Type*} {m : MeasurableSpace Ω} [TopologicalSpace Ω] [CompactSpace Ω]
  [mΩ : MeasurableSpace Ω] [BorelSpace Ω] [StandardBorelSpace Ω] {ν : Measure Ω}
  [IsProbabilityMeasure ν] {T : Turn Ω} {E X Y W U D D₁ D₂ G G₁ G₂ : Ω → ℝ} {C K r : ℝ}
  {M : ℝ → ℝ}


/-- The bound of the mean of the quadratic remainder. -/
def remainderMoment (C K : ℝ) (M : ℝ → ℝ) : ℝ :=
  ((1 + C) * Real.exp (3 * C) + 2) * (2 * K + 2 * K ^ 2 + M 6) + 2 * envelopeMoment C M 1

theorem integrable_cond (hm : m ≤ mΩ) (hF : Continuous D) : Integrable (cond m ν D) ν := by
  obtain ⟨c, -, hc⟩ := exists_bound hF
  exact integrable_bounded ((measurable_cond hF).mono hm le_rfl) (abs_cond_le hc)

theorem IsTurn.integral_remainder (hm : m ≤ mΩ) (h : IsTurn m ν T E X Y W U C K M)
    (hD : IsSmooth T D D₁ D₂ K) (hs : ∫ σ, D σ ^ 2 ∂ν ≤ K) :
    Integrable (remainder m ν C K X D) ν ∧
      ∫ ω, remainder m ν C K X D ω ∂ν ≤ remainderMoment C K M := by
  have hDc := hD.first.base
  have hXc := h.regular.first.slope
  have hmaj : Continuous (majorant K X D) := by unfold majorant; fun_prop
  obtain ⟨h4, h5⟩ := h.regular.envelope_pow hm h.moment 1
  have hle (ω : Ω) : envelope m ν C X 1 ω ^ 2 ≤ envelope m ν C X 1 ω ^ 4 :=
    pow_le_pow_right₀ (h.regular.one_le_envelope 1 ω) (by norm_num)
  have hem : Measurable (envelope m ν C X 1) :=
    ((measurable_cond (m := m) (ν := ν) (by fun_prop)).mono hm le_rfl).const_mul _
  have h6 : Integrable (fun ω => envelope m ν C X 1 ω ^ 2) ν :=
    h4.mono' (hem.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle ω)
  have h7 : ∫ ω, envelope m ν C X 1 ω ^ 2 ∂ν ≤ envelopeMoment C M 1 :=
    (integral_mono h6 h4 hle).trans h5
  have h8 := integrable_cond (ν := ν) hm hmaj
  have h9 : ∫ ω, cond m ν (majorant K X D) ω ∂ν ≤ 2 * K + 2 * K ^ 2 + M 6 := by
    rw [integral_cond hm hmaj]
    have i1 : Integrable (fun σ => D σ ^ 2) ν := Turn.integrable_continuous (by fun_prop)
    have i2 : Integrable (fun σ => Real.exp (6 * |X σ|)) ν := Turn.integrable_continuous (by fun_prop)
    have h10 : ∫ σ, majorant K X D σ ∂ν ≤
        ∫ σ, (2 * D σ ^ 2 + 2 * K ^ 2 + Real.exp (6 * |X σ|)) ∂ν := by
      refine integral_mono (Turn.integrable_continuous hmaj)
        (((i1.const_mul 2).add (integrable_const _)).add i2) fun σ => ?_
      simp only [majorant]
      nlinarith [sq_abs (D σ), sq_nonneg (|D σ| - K)]
    refine h10.trans ?_
    have i3 : Integrable (fun σ => 2 * D σ ^ 2 + 2 * K ^ 2) ν :=
      (i1.const_mul 2).add (integrable_const _)
    rw [integral_add i3 i2, integral_add (i1.const_mul 2) (integrable_const _), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    linarith [h.moment 6 (by norm_num)]
  have hC : 0 ≤ C := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure ν
    exact (abs_nonneg _).trans (h.regular.bound_second ω)
  refine ⟨(h8.const_mul _).add (h6.const_mul 2), ?_⟩
  unfold remainder remainderMoment
  rw [integral_add (h8.const_mul _) (h6.const_mul 2), integral_const_mul, integral_const_mul]
  gcongr

omit [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [StandardBorelSpace Ω] in
theorem integrable_min_one {F : Ω → ℝ} (hF : Measurable F) :
    Integrable (fun ω => min 1 |F ω|) ν :=
  integrable_bounded (c := 1) (measurable_const.min (continuous_abs.measurable.comp hF)) fun ω => by
    rw [abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
    exact min_le_left _ _

omit [CompactSpace Ω] in
theorem measurable_condSlope (hm : m ≤ mΩ) (hX : Continuous X) (hD : Continuous D)
    (hD' : Continuous D₁) : Measurable (condSlope m ν X D D₁) :=
  ((measurable_cond (hD'.add (hD.mul hX))).mono hm le_rfl).sub
    (((measurable_cond hD).mono hm le_rfl).mul ((measurable_cond hX).mono hm le_rfl))

/-- The integrated bound at one fixed time and one fixed truncation. -/
theorem integral_near (hm : m ≤ mΩ) (h : IsTurn m ν T E X Y W U C K M) (hD : IsSmooth T D D₁ D₂ K)
    (hs : ∫ σ, D σ ^ 2 ∂ν ≤ K) (hb : IsBalanced m ν T E D) (hG : T.HasSlope G G₁)
    (hG' : T.HasSlope G₁ G₂) (hG₂ : ∀ σ, |G₂ σ| ≤ K) (hr : |r| ≤ K) {δ : ℝ}
    (h1 : ∫ ω, |cond m ν D ω - G ω| ∂ν ≤ δ) (h2 : ∫ ω, min 1 |G₁ ω - r| ∂ν ≤ δ) {t R : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hR : 1 ≤ R) :
    t * ∫ ω, min 1 |condSlope m ν X D D₁ ω - r| ∂ν ≤
      (1 + R) ^ 2 * δ + (K + 3) / R + (2 * K + remainderMoment C K M) * t ^ 2 := by
  have hDc := hD.first.base
  have hXc := h.regular.first.slope
  have hUc := h.total
  have hGc := hG.base
  have hTc := T.continuous_right t
  have hdiff : Measurable fun ω => |cond m ν D ω - G ω| :=
    continuous_abs.measurable.comp (((measurable_cond hDc).mono hm le_rfl).sub hGc.measurable)
  have hdb : ∃ c, ∀ ω, |(|cond m ν D ω - G ω|)| ≤ c := by
    obtain ⟨c, -, hc⟩ := exists_bound hDc
    obtain ⟨d, -, hd⟩ := exists_bound hGc
    refine ⟨c + d, fun ω => ?_⟩
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (abs_cond_le hc ω) (hd ω))
  obtain ⟨c, hc⟩ := hdb
  have hexp : Continuous fun ω => Real.exp (U (T.move t ω) - U ω) := by fun_prop
  obtain ⟨d, -, hd⟩ := exists_bound hexp
  have i1 : Integrable (fun ω => |cond m ν D (T.move t ω) - G (T.move t ω)| *
      Real.exp (U (T.move t ω) - U ω)) ν :=
    integrable_bounded (c := c * d) ((hdiff.comp hTc.measurable).mul hexp.measurable) fun ω => by
      rw [abs_mul]
      exact mul_le_mul (hc _) (hd ω) (abs_nonneg _) ((abs_nonneg _).trans (hc ω))
  have i2 : Integrable (fun ω => Real.exp (-(U (T.move t ω) - U ω))) ν :=
    Turn.integrable_continuous (by fun_prop)
  have i3 : Integrable (fun ω => |cond m ν D ω - G ω|) ν := integrable_bounded hdiff hc
  have i4 : Integrable (fun ω => min 1 |G₁ ω - r|) ν :=
    integrable_min_one (hG.slope.measurable.sub_const r)
  have hq := (measurable_ctilt (m := m) (ν := ν) (T := T) (F := fun _ => 1) continuous_const
    h.regular.first.base t).mono hm le_rfl
  obtain ⟨b, hb0, hqb⟩ := exists_bound_ctilt (m := m) (ν := ν) (T := T) (F := fun _ => 1)
    continuous_const h.regular.first.base t
  have i5 : Integrable (fun ω => ctilt m ν T E (fun _ => 1) t ω ^ 2) ν :=
    integrable_bounded (c := b ^ 2) (hq.pow_const 2) fun ω => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hqb ω) 2
  obtain ⟨i6, e6⟩ := h.integral_remainder hm hD hs
  have e1 := h.invariant t _ hdiff ⟨c, hc⟩
  have e2 := h.inverse t (by rwa [abs_of_nonneg ht])
  have e5 : ∫ ω, ctilt m ν T E (fun _ => 1) t ω ^ 2 ∂ν = 1 := by
    simpa using h.balanced.integral_sq t (F := fun _ => 1) measurable_const ⟨1, by simp⟩
  have hR0 : 0 < R := by linarith
  have hK : 0 ≤ K := (abs_nonneg r).trans hr
  have j1 := i1.const_mul (R ^ 2)
  have j2 := i2.div_const R
  have j3 := i3.const_mul R
  have j4 := i4.const_mul (1 + R)
  have j5 := i5.const_mul (3 / R + K * t ^ 2)
  have jc : Integrable (fun _ : Ω => K * t ^ 2) ν := integrable_const _
  have j6 := i6.mul_const (t ^ 2)
  have key := integral_mono_ae ((integrable_min_one ((measurable_condSlope hm hXc hDc
    hD.first.slope).sub_const r)).const_mul t)
    ((((((j1.add j2).add j3).add j4).add j5).add jc).add j6)
    (point_near hm h hD hb hG hG' hG₂ hr ht ht1 hR)
  rw [integral_add' (((((j1.add j2).add j3).add j4).add j5).add jc) j6,
    integral_add' ((((j1.add j2).add j3).add j4).add j5) jc,
    integral_add' (((j1.add j2).add j3).add j4) j5, integral_add' ((j1.add j2).add j3) j4,
    integral_add' (j1.add j2) j3, integral_add' j1 j2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_div,
    e1, e5, integral_const, probReal_univ, one_smul, mul_one] at key
  refine key.trans ?_
  have f1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg R)
  have f2 : (∫ ω, Real.exp (-(U (T.move t ω) - U ω)) ∂ν) / R ≤ K / R := by gcongr
  have f3 := mul_le_mul_of_nonneg_left h1 hR0.le
  have f4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + R by linarith)
  have f6 := mul_le_mul_of_nonneg_right e6 (sq_nonneg t)
  have f7 : (K + 3) / R = K / R + 3 / R := add_div _ _ _
  have f8 : ∫ ω, remainder m ν C K X D ω * t ^ 2 ∂ν = (∫ ω, remainder m ν C K X D ω ∂ν) * t ^ 2 :=
    integral_mul_const _ _
  rw [f7, f8]
  linarith

/-- The uniform modulus. -/
theorem exists_near (C K : ℝ) (M : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ {T : Turn Ω} {E X Y W U D D₁ D₂ G G₁ G₂ : Ω → ℝ} {r : ℝ}, m ≤ mΩ →
      IsTurn m ν T E X Y W U C K M → IsSmooth T D D₁ D₂ K → ∫ σ, D σ ^ 2 ∂ν ≤ K →
      IsBalanced m ν T E D → T.HasSlope G G₁ → T.HasSlope G₁ G₂ → (∀ σ, |G₂ σ| ≤ K) → |r| ≤ K →
      ∫ ω, |cond m ν D ω - G ω| ∂ν ≤ δ → ∫ ω, min 1 |G₁ ω - r| ∂ν ≤ δ →
        ∫ ω, min 1 |condSlope m ν X D D₁ ω - r| ∂ν ≤ ε := by
  let L := |2 * K + remainderMoment C K M| + 1
  have hL : 0 < L := by positivity
  let t := min 1 (ε / (3 * L))
  have ht : 0 < t := by positivity
  let R := max 1 (3 * (|K| + 3) / (t * ε))
  have hR : 1 ≤ R := le_max_left _ _
  let δ := t * ε / (3 * (1 + R) ^ 2)
  refine ⟨δ, by positivity, fun hm h hD hs hb hG hG' hG₂ hr h1 h2 => ?_⟩
  have key := integral_near hm h hD hs hb hG hG' hG₂ hr h1 h2 ht.le (min_le_left _ _) hR
  have k1 : (1 + R) ^ 2 * δ = t * (ε / 3) := by
    have : (1 + R) ^ 2 ≠ 0 := by positivity
    simp only [δ]
    field_simp
  have k2 : (K + 3) / R ≤ t * (ε / 3) := by
    rw [div_le_iff₀ (by linarith)]
    have h3 : 3 * (|K| + 3) / (t * ε) ≤ R := le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at h3
    linarith [le_abs_self K]
  have k3 : (2 * K + remainderMoment C K M) * t ^ 2 ≤ t * (ε / 3) := by
    have h3 : t * L ≤ ε / 3 := by
      have h4 : t ≤ ε / (3 * L) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h4
      linarith
    have h5 : 2 * K + remainderMoment C K M ≤ L :=
      (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
    calc _ ≤ L * t ^ 2 := by gcongr
      _ = t * (t * L) := by ring
      _ ≤ _ := by gcongr
  rw [k1] at key
  refine le_of_mul_le_mul_left ?_ ht
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
