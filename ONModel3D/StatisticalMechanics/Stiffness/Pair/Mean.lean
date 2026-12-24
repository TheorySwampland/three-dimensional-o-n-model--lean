module

public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Compare

/-! The comparison of the slopes of two conditional means after integration,
continuity/scalar-variance/slice.md (3). The constants depend on the moments of
the observable and of the variations of the energies only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open MeasureTheory ProbabilityTheory
open Orbit

variable {Ω : Type*} {m m' : MeasurableSpace Ω} [TopologicalSpace Ω] [CompactSpace Ω]
  [mΩ : MeasurableSpace Ω] [BorelSpace Ω] [StandardBorelSpace Ω] {ν : Measure Ω}
  [IsProbabilityMeasure ν] {T : Turn Ω} {E X Y W U J J₂ J₃ D D₁ D₂ : Ω → ℝ} {C K r : ℝ}
  {M : ℝ → ℝ}

omit [BorelSpace Ω] in
theorem exists_bound_condSlope (hX : Continuous X) (hD : Continuous D) (hD₁ : Continuous D₁) :
    ∃ c, ∀ ω, |condSlope m ν X D D₁ ω| ≤ c := by
  obtain ⟨a, ha, h1⟩ := exists_bound (hD₁.add (hD.mul hX))
  obtain ⟨b, hb, h2⟩ := exists_bound hD
  obtain ⟨c, hc, h3⟩ := exists_bound hX
  refine ⟨a + b * c, fun ω => (abs_sub _ _).trans (add_le_add (abs_cond_le h1 ω) ?_)⟩
  rw [abs_mul]
  exact mul_le_mul (abs_cond_le h2 ω) (abs_cond_le h3 ω) (abs_nonneg _) hb

theorem integral_excess (hm : m ≤ mΩ) (hm' : m' ≤ mΩ) (h : IsRegular T E X Y W C)
    (h' : IsRegular T U J J₂ J₃ C) (hM : ∀ r, 0 ≤ r → ∫ σ, Real.exp (r * |X σ|) ∂ν ≤ M r)
    (hM' : ∀ r, 0 ≤ r → ∫ σ, Real.exp (r * |J σ|) ∂ν ≤ M r) (hD : Continuous D)
    (hD4 : ∫ σ, D σ ^ 4 ∂ν ≤ K) : Integrable (excess m m' ν C K X J D) ν ∧
      ∫ ω, excess m m' ν C K X J D ω ∂ν ≤ excessMoment C K M := by
  have hJ := h'.first.slope
  obtain ⟨a1, b1⟩ := h.envelope_pow hm hM 1
  obtain ⟨a2, b2⟩ := h'.envelope_pow hm' hM' 1
  obtain ⟨a3, b3⟩ := integral_remainder_sq hm h hM hD hD4
  obtain ⟨a4, b4⟩ := integral_remainder_sq hm' h' hM' hD hD4
  have a5 : Integrable (fun ω => Real.exp (2 * |J ω|)) ν := Turn.integrable_continuous (by fun_prop)
  have i1 := a5.const_mul (Real.exp (2 * C))
  have i2 := i1.add (a2.const_mul 4)
  have i3 := i2.add (a1.const_mul 2)
  have i4 := i3.add a3
  have i5 := i4.add a4
  have e : excess m m' ν C K X J D = ((((fun ω => Real.exp (2 * C) * Real.exp (2 * |J ω|)) +
      fun ω => 4 * envelope m' ν C J 1 ω ^ 4) + fun ω => 2 * envelope m ν C X 1 ω ^ 4) +
        fun ω => remainder m ν C K X D ω ^ 2) + (fun ω => remainder m' ν C K J D ω ^ 2) +
          fun _ => 1 := rfl
  rw [e]
  refine ⟨i5.add (integrable_const 1), ?_⟩
  rw [integral_add' i5 (integrable_const 1), integral_add' i4 a4, integral_add' i3 a3,
    integral_add' i2 (a1.const_mul 2), integral_add' i1 (a2.const_mul 4), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul, excessMoment]
  have := mul_le_mul_of_nonneg_left (hM' 2 zero_le_two) (Real.exp_nonneg (2 * C))
  linarith

/-- The integrated comparison at one time. -/
theorem integral_compare (hm : m ≤ mΩ) (hm' : m' ≤ mΩ) (h : IsRegular T E X Y W C)
    (h' : IsRegular T U J J₂ J₃ C) (hM : ∀ r, 0 ≤ r → ∫ σ, Real.exp (r * |X σ|) ∂ν ≤ M r)
    (hM' : ∀ r, 0 ≤ r → ∫ σ, Real.exp (r * |J σ|) ∂ν ≤ M r) (hD : IsSmooth T D D₁ D₂ K)
    (hD4 : ∫ σ, D σ ^ 4 ∂ν ≤ K) (hr : |r| ≤ K) (hs : IsSteady ν T U)
    (hT : ∀ t, Measurable[m', m'] (T.move t))
    (tr : ∀ t, ∀ᵐ ω ∂ν, ctilt m ν T E D t ω =
      cond m ν D (T.move t ω) * ctilt m ν T E (fun _ => 1) t ω) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    t * ∫ ω, |condSlope m' ν J D D₁ ω - r| ∂ν ≤ t ^ 2 * (2 * excessMoment C K M) +
      (t ^ 2)⁻¹ * (2 * ∫ ω, (cond m' ν D ω - cond m ν D ω) ^ 2 ∂ν) +
        ∫ ω, |condSlope m ν X D D₁ ω - r| ^ 2 ∂ν := by
  have hDc := hD.first.base
  have hU := h'.first.base
  obtain ⟨i1, e1⟩ := integral_excess hm hm' h h' hM hM' hDc hD4
  obtain ⟨c, h0, hc⟩ := exists_bound hDc
  have ma : Measurable fun ω => (cond m' ν D ω - cond m ν D ω) ^ 2 :=
    (((measurable_cond hDc).mono hm' le_rfl).sub ((measurable_cond hDc).mono hm le_rfl)).pow_const 2
  have ba : ∃ c, ∀ ω, |(cond m' ν D ω - cond m ν D ω) ^ 2| ≤ c := ⟨(c + c) ^ 2, fun ω => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add (abs_cond_le hc ω) (abs_cond_le hc ω))) 2⟩
  have i2 : Integrable (fun ω => (cond m' ν D ω - cond m ν D ω) ^ 2) ν := by
    obtain ⟨d, hd⟩ := ba
    exact integrable_bounded ma hd
  have e2 := hs t _ ma ba
  have i3 : Integrable (fun ω => (cond m' ν D (T.move t ω) - cond m ν D (T.move t ω)) ^ 2 *
      Real.exp (U (T.move t ω) - U ω)) ν := by
    have hw : Continuous fun ω => Real.exp (U (T.move t ω) - U ω) :=
      ((hU.comp (T.continuous_right t)).sub hU).rexp
    obtain ⟨d, hd⟩ := ba
    obtain ⟨b, -, hb⟩ := exists_bound hw
    obtain ⟨k, hk⟩ := bounded_mul (F := fun ω => (cond m' ν D (T.move t ω) -
      cond m ν D (T.move t ω)) ^ 2) ⟨d, fun ω => hd _⟩ ⟨b, hb⟩
    exact integrable_bounded ((ma.comp (T.continuous_right t).measurable).mul hw.measurable) hk
  have m4 : Measurable (condSlope m ν X D D₁) :=
    measurable_condSlope hm h.first.slope hDc hD.first.slope
  have m5 : Measurable (condSlope m' ν J D D₁) :=
    measurable_condSlope hm' h'.first.slope hDc hD.first.slope
  have i4 : Integrable (fun ω => |condSlope m ν X D D₁ ω - r| ^ 2) ν := by
    obtain ⟨d, hd⟩ := exists_bound_condSlope (m := m) (ν := ν) h.first.slope hDc hD.first.slope
    refine integrable_bounded (c := (d + |r|) ^ 2) ((continuous_abs.measurable.comp
      (m4.sub_const r)).pow_const 2) fun ω => ?_
    rw [abs_pow, abs_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hd ω) le_rfl)) 2
  have i5 : Integrable (fun ω => |condSlope m' ν J D D₁ ω - r|) ν := by
    obtain ⟨d, hd⟩ := exists_bound_condSlope (m := m') (ν := ν) h'.first.slope hDc hD.first.slope
    refine integrable_bounded (c := d + |r|) (continuous_abs.measurable.comp
      (m5.sub_const r)) fun ω => ?_
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hd ω) le_rfl)
  have j1 := (i1.const_mul 2).const_mul (t ^ 2)
  have j2 := (i3.add i2).const_mul (t ^ 2)⁻¹
  have key := integral_mono_ae (i5.const_mul t) ((j1.add j2).add i4) (by
    filter_upwards [tr t, hs.transport hm' hT hU hDc t] with ω e e'
    have h1 := point_compare h h' hD hr ht ht1 e e'
    simp only [sq_abs (cond m' ν D _ - cond m ν D _)] at h1
    exact h1)
  rw [integral_add' (j1.add j2) i4, integral_add' j1 j2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_add' i3 i2, e2] at key
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 zero_le_two) (sq_nonneg t)
  have h2 : ∫ ω, (cond m' ν D ω - cond m ν D ω) ^ 2 ∂ν + ∫ ω, (cond m' ν D ω - cond m ν D ω) ^ 2 ∂ν =
      2 * ∫ ω, (cond m' ν D ω - cond m ν D ω) ^ 2 ∂ν := by ring
  rw [h2] at key
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
