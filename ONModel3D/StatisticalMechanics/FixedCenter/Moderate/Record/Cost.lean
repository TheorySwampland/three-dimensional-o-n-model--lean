module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Pendant

/-! The cost of the pendant readings: their densities are paid by the mean square distances of
the reference densities and by the square of the field and of the anisotropy. See
research/critical-state/work/moderate.md, section 三, item 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {N : ℕ+} {a b : Fin N} (hab : a ≠ b) {s h p : ℝ} {k : ℕ}
  {ν : Measure (DyadicTorus k → Spin N)} [IsProbabilityMeasure ν]

theorem base_inv_sq_le (u : Spin N) : (Pressure.base N)⁻¹ ^ 2 ≤ Real.exp 2 := by
  have h6 := inv_anti₀ (Real.exp_pos _) (base_mem u).1
  rw [← Real.exp_neg, neg_neg] at h6
  refine (pow_le_pow_left₀ (inv_nonneg.mpr (Pressure.base_pos N).le) h6 2).trans_eq ?_
  rw [← Real.exp_natCast_mul]
  norm_num

theorem cost_arith {x y z l q r : ℝ} (h1 : x ≤ 2 * (l * y) + 2 * z) (h2 : z ≤ 16 * q * r)
    (h3 : l * y ≤ Real.exp 2 * y) : x ≤ 2 * Real.exp 2 * y + 32 * q * r := by
  linarith

/-- A small reading has a small mean square distance. -/
theorem Kernel.gap_small_le {ρ : Measure (Outcome a b)} [IsProbabilityMeasure ρ] {κ : Type}
    [Fintype κ] [DecidableEq κ] {g : κ → Outcome a b → (DyadicTorus k → Spin N) → ℝ}
    (hg : Kernel ρ g) {G : (DyadicTorus k → Spin N) → ℝ} (hG : Continuous G) {r : ℝ}
    (h7 : ∀ ω, |G ω| ≤ r) : gap ν ρ g Finset.univ G (∫ ω, G ω ∂ν) ≤ 4 * r ^ 2 := by
  refine (hg.gap_le hG _).trans ?_
  have h9 : |∫ ω, G ω ∂ν| ≤ r := abs_integral_le_integral_abs.trans
    ((integral_mono (integrable_continuous hG.abs) (integrable_const r) h7).trans (by simp))
  have h10 := integral_mono (μ := ν) (integrable_continuous
    ((hG.sub (continuous_const (y := ∫ ω, G ω ∂ν))).pow 2)) (integrable_const (4 * r ^ 2))
      fun ω => by
        have e1 := abs_le.mp (h7 ω)
        have e2 := abs_le.mp h9
        have e3 : |G ω - ∫ ω, G ω ∂ν| ≤ 2 * r := abs_le.mpr ⟨by linarith, by linarith⟩
        have e4 := pow_le_pow_left₀ (abs_nonneg _) e3 2
        rw [sq_abs] at e4
        exact e4.trans_eq (by ring)
  simpa using h10

theorem continuous_quotient_section (z : Disc a b) :
    Continuous fun u : Spin N => quotient hab s h z u := by
  have h0 : Continuous fun u : Spin N => (z, u) := Continuous.prodMk_right z
  have h1 := Continuous.comp (g := fun q : Disc a b × Spin N => quotient hab s h q.1 q.2)
    (continuous_quotient hab s h) h0
  exact h1

/-- The mean square distance of the density of one projection. -/
theorem quotient_gap_le (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    {ρ : Measure (Outcome a b)} [IsProbabilityMeasure ρ] {κ : Type} [Fintype κ] [DecidableEq κ]
    {g : κ → Outcome a b → (DyadicTorus k → Spin N) → ℝ} (hg : Kernel ρ g) (z : Disc a b)
    (t : DyadicTorus k) :
    gap ν ρ g Finset.univ (fun ω => quotient hab s h z (ω t)) (∫ ω, quotient hab s h z (ω t) ∂ν) ≤
      2 * Real.exp 2 * gap ν ρ g Finset.univ (fun ω => density hab z (ω t))
        (∫ ω, density hab z (ω t) ∂ν) + 32 * Real.exp 12 * (h + s) ^ 2 := by
  let l : ℝ := (Pressure.base N)⁻¹
  let G : (DyadicTorus k → Spin N) → ℝ := fun ω => density hab z (ω t)
  let E : (DyadicTorus k → Spin N) → ℝ := fun ω => quotient hab s h z (ω t) - l * G ω
  have hG : Continuous G := continuous_site (continuous_density hab z) t
  have hQ : Continuous fun ω : DyadicTorus k → Spin N => quotient hab s h z (ω t) :=
    continuous_site (continuous_quotient_section hab z) t
  have hE : Continuous E := hQ.sub (hG.const_mul l)
  have h1 := hg.gap_add_le (μ := ν) (J := Finset.univ) (hG.const_mul l) hE
    (l * ∫ ω, G ω ∂ν) (∫ ω, E ω ∂ν)
  have h2 (ω : DyadicTorus k → Spin N) : l * G ω + E ω = quotient hab s h z (ω t) :=
    add_sub_cancel _ _
  have h3 : l * ∫ ω, G ω ∂ν + ∫ ω, E ω ∂ν = ∫ ω, quotient hab s h z (ω t) ∂ν := by
    rw [← integral_const_mul, ← integral_add ((integrable_continuous hG).const_mul _)
      (integrable_continuous hE)]
    simp only [h2]
  have h4 := hg.gap_affine (μ := ν) (J := Finset.univ) hG 0 l (∫ ω, G ω ∂ν)
  simp only [zero_add] at h4
  simp only [h2] at h1
  rw [h3, h4] at h1
  have h8 := hg.gap_small_le (ν := ν) hE (r := 2 * Real.exp 6 * (h + s)) fun ω =>
    abs_quotient_sub_le hab hs hs1 hh hh1 z (ω t)
  have h12 : 4 * (2 * Real.exp 6 * (h + s)) ^ 2 = 16 * Real.exp 12 * (h + s) ^ 2 := by
    rw [mul_pow, mul_pow, ← Real.exp_natCast_mul]
    norm_num
    ring
  rw [h12] at h8
  have h13 := ν.nonempty_of_neZero
  have h11 := mul_le_mul_of_nonneg_right (base_inv_sq_le (h13.some t))
    (hg.gap_nonneg (μ := ν) (J := Finset.univ) (G := G) (∫ ω, G ω ∂ν))
  exact cost_arith h1 h8 h11

/-- The record of the pendants is sparse with the strength of its coins. -/
theorem sparse_reading (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) : Sparse ν (outcomeLaw a b p) (readings hab)
      (reading (T := DyadicTorus k) hab s h) toll ((h + s) ^ 2) p := by
  intro κ _ _ g m hm hg hb
  have := outcome_probability (a := a) (b := b) hp hp1
  have hf := kernel_reading (T := DyadicTorus k) hab hs hs1 hh hh1 hp hp1
  let Γ : DyadicTorus k → Disc a b → ℝ := fun t z =>
    gap ν (outcomeLaw a b p) g Finset.univ (fun ω => quotient hab s h z (ω t))
      (∫ ω, quotient hab s h z (ω t) ∂ν)
  have hsec (t : DyadicTorus k) (x : Outcome a b) := hf.section_continuous t x
  have hΓ (t : DyadicTorus k) : Continuous (Γ t) := by
    have h1 := (hg.sum hf).gap_continuous (μ := ν)
      (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) (.inr t)
    have h2 : Continuous fun z : Disc a b => (((true, z), true) : Outcome a b) := by fun_prop
    have h3 := h1.comp h2
    refine h3.congr fun z => ?_
    simp only [Function.comp_apply, Sum.elim_inr]
    refine (gap_sum hg (hsec t _) _).trans ?_
    simp only [Γ, single, Sum.elim_inr, reading_true]
  have h4 (t : DyadicTorus k) (x : Outcome a b) : gap ν (outcomeLaw a b p) g Finset.univ
      (reading hab s h t x) (single ν (reading hab s h) t x) = bit x.1.1 * Γ t x.1.2 := by
    obtain ⟨⟨x, z⟩, y⟩ := x
    cases x
    · have h5 := hg.gap_affine (μ := ν) (J := Finset.univ) (continuous_const (y := (0 : ℝ))) 1 0 0
      simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul] at h5
      simp only [single, reading_false, integral_const, probReal_univ, one_smul, h5]
      simp [bit]
    · simp only [single, reading_true, Γ]
      simp [bit]
  have h6 (t : DyadicTorus k) : ∫ x, gap ν (outcomeLaw a b p) g Finset.univ
      (reading hab s h t x) (single ν (reading hab s h) t x) ∂outcomeLaw a b p =
        p * ∫ z, Γ t z ∂discLaw a b := by
    simp only [h4]
    have h7 := integral_outcome (a := a) (b := b) hp hp1 (g := fun q => bit q.1 * Γ t q.2)
      ((continuous_bit.comp continuous_fst).mul ((hΓ t).comp continuous_snd))
    refine h7.trans ?_
    simp [bit]
  simp only [h6, ← Finset.mul_sum]
  rw [← integral_finsetSum _ fun t _ => integrable_continuous (hΓ t)]
  set V : ℝ := (Fintype.card (DyadicTorus k) : ℝ) with hV
  have hV0 : 0 ≤ V := Nat.cast_nonneg _
  have h8 : ∫ z, ∑ t, Γ t z ∂discLaw a b ≤ toll * (V * (m + (h + s) ^ 2)) := by
    refine (integral_mono (integrable_continuous (continuous_finsetSum _ fun t _ => hΓ t))
      (integrable_const (toll * (V * (m + (h + s) ^ 2)))) fun z => ?_).trans (by simp)
    refine (Finset.sum_le_sum fun t _ => quotient_gap_le hab hs hs1 hh hh1 hg z t).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← hV]
    have h9 := mul_le_mul_of_nonneg_left (hb _ (density_mem hab z))
      (by positivity : 0 ≤ 2 * Real.exp 2)
    have h10 : 0 ≤ 32 * Real.exp 12 * (V * m) + 2 * Real.exp 2 * (V * (h + s) ^ 2) := by
      positivity
    unfold toll
    linarith
  refine (mul_le_mul_of_nonneg_left h8 hp).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
