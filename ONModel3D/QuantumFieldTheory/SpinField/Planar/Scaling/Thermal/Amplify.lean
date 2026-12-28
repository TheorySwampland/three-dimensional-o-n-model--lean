module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Definition

/-! Fixed-dose amplification in the thermal argument of xy-cft/uniqueness.md (6)–(7).
The unit-dose lower bound applies at the shorter integer length. The scale ratio
and the putative cap are used only on the given realizing sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Filter

variable {β y : ℝ} {T : ℕ → ℝ} {m : ℝ → ℝ} {u : ℕ → ℕ}

/-- Every fixed positive dose eventually gives a subcritical positive temperature. -/
theorem eventually_temperature_mem (hβ : 0 < β) (hT : Tendsto T atTop atTop)
    {q : ℝ} (hq : 0 < q) :
    ∀ᶠ n in atTop, temperature β T n q ∈ Set.Ioo 0 β := by
  filter_upwards [hT.eventually_gt_atTop 0, (hT.const_div_atTop q).eventually_lt_const hβ]
    with n hn h
  exact ⟨sub_pos.mpr h, sub_lt_self _ (div_pos hq hn)⟩

/-- For each fixed magnification, any dose above the limiting scale ratio
transfers the lower bound from the shorter length with a factor of `a`. -/
theorem Ratio.amplify (hr : Ratio T u y) (hβ : 0 < β) (hT : Tendsto T atTop atTop)
    (hm : AntitoneOn m (Set.Ioo 0 β)) (hu : Tendsto u atTop atTop)
    {c : ℝ} (hc : 0 < c) (hl : ∀ᶠ n in atTop, c ≤ rate β T m n 1)
    {a : ℕ} (ha : 1 < a) {q : ℝ} (hq : (a : ℝ) ^ y < q) :
    ∀ᶠ i in atTop, (a : ℝ) * c ≤ rate β T m (u i) q := by
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have hq₀ := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr ha₀) y).trans hq
  have hdiv : Tendsto (fun i => u i / a) atTop atTop :=
    (Nat.tendsto_div_const_atTop ha₀.ne').comp hu
  filter_upwards [hdiv.eventually hl,
    hdiv.eventually (eventually_temperature_mem hβ hT zero_lt_one),
    hu.eventually (eventually_temperature_mem hβ hT hq₀),
    (hT.comp hu).eventually_gt_atTop 0, (hr a ha).eventually_lt_const hq]
    with i hsmall h₁ h₂ hn hratio
  have htemp : temperature β T (u i) q ≤ temperature β T (u i / a) 1 := by
    apply sub_le_sub_left
    rw [le_div_iff₀ (show 0 < T (u i) from hn), one_div_mul_eq_div]
    exact hratio.le
  have hpos : 0 < m (temperature β T (u i / a) 1) :=
    pos_of_mul_pos_right (hc.trans_le hsmall) (Nat.cast_nonneg _)
  have hlen : ((u i / a : ℕ) : ℝ) * a ≤ u i := by
    exact_mod_cast Nat.div_mul_le_self (u i) a
  calc
    _ ≤ (a : ℝ) * rate β T m (u i / a) 1 := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _)
    _ = ((u i / a : ℕ) : ℝ) * a * m (temperature β T (u i / a) 1) := by
      rw [rate, ← mul_assoc, mul_comm (a : ℝ)]
    _ ≤ _ := mul_le_mul hlen (hm h₂ h₁ htemp) hpos.le (Nat.cast_nonneg _)

/-- A common cap for all fixed doses contradicts the unit-dose lower bound.
Choose the magnification before taking the eventual estimates at dose `2 * a ^ y`. -/
theorem not_capped (hβ : 0 < β) (hT : Tendsto T atTop atTop)
    (hm : AntitoneOn m (Set.Ioo 0 β)) (hu : Tendsto u atTop atTop)
    (hr : Ratio T u y) (hp : Positive β T m) : ¬ Capped β T m u := by
  obtain ⟨c, hc, hl⟩ := hp
  rintro ⟨C, hC⟩
  obtain ⟨a, ha⟩ := exists_nat_gt (max 1 (C / c))
  obtain ⟨ha₁, haC⟩ := max_lt_iff.mp ha
  have hpow := Real.rpow_pos_of_pos (zero_lt_one.trans ha₁) y
  have hq := lt_mul_of_one_lt_left hpow one_lt_two
  have hlow := hr.amplify hβ hT hm hu hc hl (Nat.one_lt_cast.mp ha₁) hq
  obtain ⟨i, hi, hi'⟩ := (hlow.and (hC _ (hpow.trans hq))).exists
  exact ((div_lt_iff₀ hc).mp haC).not_ge (hi.trans hi')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
