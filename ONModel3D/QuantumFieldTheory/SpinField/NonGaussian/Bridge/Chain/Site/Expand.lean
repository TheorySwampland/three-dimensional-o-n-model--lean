module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Series

/-! The mean of an exponential source with prescribed legs is the sum of its normalized words. The total window masses bound every word geometrically in the numbers of legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Signed Prediction Projection
open StatisticalMechanics.PhaseDiagram
open scoped ENNReal ComplexConjugate
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
  {a ψ b : I → ℝ}

/-- The total mass of a window. -/
def mass (a : I → ℝ) : ℝ := ∑ i, a i

omit [DecidableEq I] in
theorem mass_nonneg (ha : 0 ≤ a) : 0 ≤ mass a := Finset.sum_nonneg fun i _ => ha i

theorem lab_le (ha : 0 ≤ a) {F : (I → ℕ) → ℝ≥0∞} {c : ℝ≥0∞} (hF : ∀ p, F p ≤ c) (k : ℕ) :
    lab (fun i => ENNReal.ofReal (a i)) k F ≤ ENNReal.ofReal (mass a)^k * c := by
  induction k generalizing F with
  | zero => simpa [lab] using hF 0
  | succ k ih =>
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_right (ih fun p => hF _) _).trans_eq ?_
    rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg fun i _ => ha i,pow_succ',mul_assoc]
    rfl

theorem dbl_le (ha : 0 ≤ a) {F : (I → ℕ) → ℝ≥0∞} {c : ℝ≥0∞} (hF : ∀ p, F p ≤ c) (k : ℕ) :
    dbl (fun i => ENNReal.ofReal (a i)) k F ≤ ENNReal.ofReal (mass a)^k * c := by
  induction k generalizing F with
  | zero => simpa [dbl] using hF 0
  | succ k ih =>
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_right (ih fun p => hF _) _).trans_eq ?_
    rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg fun i _ => ha i,pow_succ',mul_assoc]
    rfl

theorem word_below (ha : 0 ≤ a) (hψ : 0 ≤ ψ) (hb : 0 ≤ b) (t : Count) (p n : I → ℕ) :
    Below g (word g a ψ b t.1 t.2.1 t.2.2 p n)
      (ENNReal.ofReal (rate (mass a) (mass b) (mass ψ) t)) := by
  intro r _ hu
  have h₀ (u v : I → ℕ) : seen g u v r ≤ Z g r := by
    rw [seen,lift]
    refine mul_le_of_le_one_right' ?_
    exact ENNReal.ofReal_le_one.mpr (Sector.residual_le_one g hu u v)
  refine (lab_le ha (fun u => dbl_le hψ (fun v => lab_le hb (fun w => h₀ _ _) t.2.1) t.2.2)
    t.1).trans_eq ?_
  rw [rate,ENNReal.ofReal_mul (pow_nonneg (mass_nonneg ha) _),
    ENNReal.ofReal_mul (pow_nonneg (mass_nonneg hb) _),ENNReal.ofReal_pow (mass_nonneg ha),
    ENNReal.ofReal_pow (mass_nonneg hb),ENNReal.ofReal_pow (mass_nonneg hψ)]
  ring

theorem rate_nonneg {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (t : Count) :
    0 ≤ rate A B D t := by unfold rate; positivity

/-- The sum of a family of numbers against the source coefficients. -/
def total (h p : ℝ) (f : Count → ℝ) : ℂ := ∑' t, coef h p t * (f t : ℂ)

/-- Absolute summability against the source coefficients. -/
def Fine (h p : ℝ) (f : Count → ℝ) : Prop := Summable fun t => coef h p t * (f t : ℂ)

theorem fine_of_le {h p A B D c : ℝ} {f : Count → ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hf : ∀ t, |f t| ≤ c * rate A B D t) : Fine h p f := by
  refine Summable.of_norm_bounded (((coef_summable h p hA hB hD).mul_left c)) fun t => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hf t) (norm_nonneg _)).trans_eq (by ring)

theorem word_fine (ha : 0 ≤ a) (hψ : 0 ≤ ψ) (hb : 0 ≤ b) (h p : ℝ) (P N : I → ℕ) :
    Fine h p fun t => nu g (word g a ψ b t.1 t.2.1 t.2.2 P N) := by
  refine fine_of_le (c := 1) (mass_nonneg ha) (mass_nonneg hb) (mass_nonneg hψ) fun t => ?_
  rw [abs_of_nonneg nu_nonneg,one_mul]
  exact ((word_below g ha hψ hb t P N).nu_le ENNReal.ofReal_ne_top).trans_eq
    (ENNReal.toReal_ofReal (rate_nonneg (mass_nonneg ha) (mass_nonneg hb) (mass_nonneg hψ) t))

omit [Fintype I] [DecidableEq I] in
theorem amplitude_norm (z : I → Circle) (i : I) : ‖Clone.amplitude 1 z i‖ = 1 := by
  simp [Clone.amplitude]

omit [DecidableEq I] in
theorem planar_norm (ha : 0 ≤ a) (z : I → Circle) : ‖planar a 1 z‖ ≤ mass a := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul,amplitude_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (ha i)]

omit [DecidableEq I] in
theorem charge_norm (hψ : 0 ≤ ψ) (z : I → Circle) : ‖charge ψ z‖ ≤ mass ψ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul,norm_pow,amplitude_norm,one_pow,mul_one,Complex.norm_real,Real.norm_of_nonneg (hψ i)]

omit [DecidableEq I] in
theorem term_norm (P N : I → ℕ) (z : I → Circle) : ‖Clone.term 1 P N z‖ = 1 := by
  simp [Clone.term]

/-- Expand the mean of the exponential source with prescribed legs. -/
theorem mean_series (ha : 0 ≤ a) (hψ : 0 ≤ ψ) (hb : 0 ≤ b) (h p : ℝ) (P N : I → ℕ) (c : ℂ) :
    StatisticalMechanics.LeeYang.mean (LY.energy g 1) (fun σ => let z := XY.points I σ
      (c * (Complex.exp (-Complex.I*(h*planar a 1 z+p*conj (planar b 1 z))) *
        Complex.exp (charge ψ z) * Clone.term 1 P N z)).re) =
      (c * total h p fun t => nu g (word g a ψ b t.1 t.2.1 t.2.2 P N)).re := by
  let Φ (t : Count) (σ : I → Spin 2) : ℂ := let z := XY.points I σ
    planar a 1 z ^ t.1 * (charge ψ z ^ t.2.2 * (conj (planar b 1 z) ^ t.2.1 * Clone.term 1 P N z))
  have hR (t : Count) : Reads g (Φ t) (word g a ψ b t.1 t.2.1 t.2.2 P N 1 / Z g 1) :=
    reads_word ha hψ hb t.1 t.2.1 t.2.2 P N
  have hs := (coef_summable h p (mass_nonneg ha) (mass_nonneg hb) (mass_nonneg hψ)).mul_left ‖c‖
  have hh := mean_hasSum (LY.admits g (1 : I → ℝ)).1 (f := fun t σ => (c * coef h p t * Φ t σ).re)
    (fun t => Complex.continuous_re.comp (continuous_const.mul (hR t).1)) (fun t σ => ?_) hs
    (F := fun σ => (c * (Complex.exp (-Complex.I*(h*planar a 1 (XY.points I σ)+
        p*conj (planar b 1 (XY.points I σ)))) * Complex.exp (charge ψ (XY.points I σ)) *
          Clone.term 1 P N (XY.points I σ))).re) fun σ => ?_
  · have ht : HasSum (fun t => (c * (coef h p t *
        (nu g (word g a ψ b t.1 t.2.1 t.2.2 P N) : ℂ))).re)
        (c * total h p fun t => nu g (word g a ψ b t.1 t.2.1 t.2.2 P N)).re :=
      Complex.hasSum_re ((word_fine g ha hψ hb h p P N).hasSum.mul_left c)
    refine hh.unique (ht.congr_fun fun t => ?_)
    rw [(hR t).2.2,← mul_assoc,Complex.re_mul_ofReal]
    rfl
  · refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,norm_mul,mul_assoc,norm_mul,norm_mul,norm_mul,norm_pow,norm_pow,norm_pow,
      term_norm,mul_one,rate,mul_comm (mass b^_)]
    have := mass_nonneg ha
    have := mass_nonneg hψ
    have := mass_nonneg hb
    gcongr
    · exact planar_norm ha _
    · exact charge_norm hψ _
    · rw [RCLike.norm_conj]; exact planar_norm hb _
  · refine Complex.hasSum_re ?_
    have he := (coef_hasSum h p (planar a 1 (XY.points I σ)) (conj (planar b 1 (XY.points I σ)))
      (charge ψ (XY.points I σ))).mul_left c |>.mul_right (Clone.term 1 P N (XY.points I σ))
    rw [mul_assoc c] at he
    refine he.congr_fun fun t => ?_
    simp only [Φ]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
