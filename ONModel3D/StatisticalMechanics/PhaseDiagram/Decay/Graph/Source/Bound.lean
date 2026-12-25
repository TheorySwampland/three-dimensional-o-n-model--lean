module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source.Tag

/-! A lower bound for successive first order factors with complex coefficients in the upper
half plane, continuity/cone-source.md. Every factor `1 + s * signal` in a causal direction
costs at most `s.im / ‖s‖`. The bound passes to the null directions by continuity, so no
theorem of Hurwitz is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source

open Filter MeasureTheory MvPolynomial
open scoped Topology
open StatisticalMechanics.LeeYang
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt (continuous_signal_adjust)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation (StableAt adjust)

variable {I : Type*} [Fintype I] {N : ℕ+} {i : Fin N} {w : Axis I N → ℝ} {s : ℂ}
  {F G : MvPolynomial (Axis I N) ℂ} {l : List (ℂ × (Axis I N → ℝ))} {H : (I → Spin N) → ℝ}

/-- The derivative of a complex polynomial in a real direction. -/
def slant (w : Axis I N → ℝ) (F : MvPolynomial (Axis I N) ℂ) : MvPolynomial (Axis I N) ℂ :=
  ∑ a, C (w a : ℂ) * pderiv a F

theorem slant_add (w : Axis I N → ℝ) (F G : MvPolynomial (Axis I N) ℂ) :
    slant w (F + G) = slant w F + slant w G := by
  simp only [slant, map_add, mul_add, Finset.sum_add_distrib]

theorem slant_C_mul (w : Axis I N → ℝ) (c : ℂ) (F : MvPolynomial (Axis I N) ℂ) :
    slant w (C c * F) = C c * slant w F := by
  simp only [slant, pderiv_C_mul, Finset.mul_sum, mul_left_comm]

theorem slant_map (w : Axis I N → ℝ) (P : MvPolynomial (Axis I N) ℝ) :
    slant w (map Complex.ofRealHom P) = map Complex.ofRealHom (dir w P) := by
  simp only [slant, dir, map_sum, map_mul, map_C, pderiv_map, Complex.ofRealHom_eq_coe]

theorem derivative_slant (F : MvPolynomial (Axis I N) ℂ) (z : Axis I N → ℂ) (w : Axis I N → ℝ) :
    (affineLineRestriction z (fun a => (w a : ℂ)) F).derivative =
      affineLineRestriction z (fun a => (w a : ℂ)) (slant w F) := by
  unfold affineLineRestriction
  induction F using MvPolynomial.induction_on with
  | C r => simp [slant]
  | add P Q hP hQ => simp only [slant_add, map_add, hP, hQ]
  | mul_X P a hP =>
    have h : slant w (P * X a) = slant w P * X a + P * C (w a : ℂ) := by
      simp only [slant, pderiv_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
      congr 1
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun b _ hb => by
        rw [pderiv_X_of_ne hb.symm, mul_zero, mul_zero], pderiv_X_self, mul_one, mul_comm]
    rw [h]
    simp only [map_mul, map_add, eval₂Hom_X', eval₂Hom_C, Polynomial.derivative_mul, hP,
      Polynomial.derivative_C, Polynomial.derivative_X]
    simp

/-- No zero in the tube over the open cone. -/
def Open (i : Fin N) (F : MvPolynomial (Axis I N) ℂ) : Prop :=
  ∀ (z : Axis I N → ℂ) (f : Axis I N → ℝ), f ∈ future I i → (∀ a, (z a).im = f a) → eval z F ≠ 0

theorem factor_bound (hs : 0 < s.im) {c : ℂ} (hc : c.im ≤ 0) : s.im / ‖s‖ ≤ ‖1 + s * c‖ := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs
  rw [div_le_iff₀ (norm_pos_iff.mpr h0)]
  have h1 : (starRingEnd ℂ s * (1 + s * c)).im = -s.im + Complex.normSq s * c.im := by
    rw [mul_add, mul_one, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.add_im,
      Complex.conj_im, Complex.im_ofReal_mul]
  have h2 := Complex.abs_im_le_norm (starRingEnd ℂ s * (1 + s * c))
  rw [norm_mul, Complex.norm_conj, h1] at h2
  have h3 := mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg s) hc
  have h4 := neg_le_abs (-s.im + Complex.normSq s * c.im)
  linarith

/-- One factor, at a point of the tube or at a real point. -/
theorem Open.step (hF : Open i F) (hw : w ∈ future I i) (hs : 0 < s.im) {z : Axis I N → ℂ}
    (hz : (fun a => (z a).im) ∈ future I i ∨ ∀ a, (z a).im = 0) :
    s.im / ‖s‖ * ‖eval z F‖ ≤ ‖eval z (F + C s * slant w F)‖ := by
  by_cases h0 : eval z F = 0
  · rw [h0, norm_zero, mul_zero]
    exact norm_nonneg _
  let q := affineLineRestriction z (fun a => (w a : ℂ)) F
  have hq (P : MvPolynomial (Axis I N) ℂ) (t : ℂ) :
      (affineLineRestriction z (fun a => (w a : ℂ)) P).eval t = eval (fun a => z a + w a * t) P := by
    rw [eval_affineLineRestriction]
  have hq0 (P : MvPolynomial (Axis I N) ℂ) :
      (affineLineRestriction z (fun a => (w a : ℂ)) P).eval 0 = eval z P := by
    rw [hq]
    simp
  have hl := logDeriv_im_nonpos q (fun t ht => by
    rw [hq]
    have him (a : Axis I N) : (z a + w a * t).im = (z a).im + t.im * w a := by
      simp [mul_comm]
    rcases hz with hz | hz
    · exact hF _ _ (future_add hz (future_smul hw ht)) fun a => by simp [him]
    · exact hF _ _ (future_smul hw ht) fun a => by simp [him, hz a]) (by rw [hq0]; exact h0)
  rw [derivative_slant, hq0, hq0] at hl
  have he : eval z (F + C s * slant w F) = (1 + s * (eval z (slant w F) / eval z F)) * eval z F := by
    rw [map_add, map_mul, eval_C]
    field_simp
  rw [he, norm_mul]
  exact mul_le_mul_of_nonneg_right (factor_bound hs hl) (norm_nonneg _)

theorem Open.next (hF : Open i F) (hw : w ∈ future I i) (hs : 0 < s.im) :
    Open i (F + C s * slant w F) := by
  intro z f hf hz
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have h := hF.step hw hs (z := z) (Or.inl (by simpa only [hz] using hf))
  exact norm_pos_iff.mp ((mul_pos (div_pos hs (norm_pos_iff.mpr hs0))
    (norm_pos_iff.mpr (hF z f hf hz))).trans_le h)

/-- Successive first order factors, the first of the list being applied first. -/
def factors : List (ℂ × (Axis I N → ℝ)) → MvPolynomial (Axis I N) ℂ → MvPolynomial (Axis I N) ℂ
  | [], F => F
  | p :: l, F => factors l (F + C p.1 * slant p.2 F)

theorem factors_linear (l : List (ℂ × (Axis I N → ℝ))) (F G : MvPolynomial (Axis I N) ℂ) (c : ℂ) :
    factors l (F + C c * G) = factors l F + C c * factors l G := by
  induction l generalizing F G with
  | nil => rfl
  | cons p l ih =>
    rw [factors, factors, factors, ← ih, slant_add, slant_C_mul]
    congr 1
    ring

theorem factors_bound (hF : Open i F) (hl : ∀ p ∈ l, 0 < p.1.im ∧ p.2 ∈ future I i)
    (x : Axis I N → ℝ) :
    (l.map fun p => p.1.im / ‖p.1‖).prod * ‖eval (fun a => (x a : ℂ)) F‖ ≤
      ‖eval (fun a => (x a : ℂ)) (factors l F)‖ := by
  induction l generalizing F with
  | nil => simp [factors]
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.forall_mem_cons.mp hl
    have h1 := hF.step hp.2 hp.1 (z := fun a => (x a : ℂ)) (Or.inr fun a => Complex.ofReal_im _)
    have h2 := ih (hF.next hp.2 hp.1) hl
    have h3 : 0 ≤ (l.map fun p => p.1.im / ‖p.1‖).prod := List.prod_nonneg fun r hr => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      exact div_nonneg (hl q hq).1.le (norm_nonneg _)
    rw [List.map_cons, List.prod_cons, factors, mul_comm (p.1.im / ‖p.1‖), mul_assoc]
    exact (mul_le_mul_of_nonneg_left h1 h3).trans h2

/-- The factors read in the spins. -/
def reading (i : Fin N) (l : List (ℂ × (Axis I N → ℝ))) (σ : I → Spin N) : ℂ :=
  (l.map fun p => 1 + p.1 * signal i p.2 σ).prod

theorem continuous_reading (i : Fin N) (l : List (ℂ × (Axis I N → ℝ))) :
    Continuous (reading i l) := by
  induction l with
  | nil => exact continuous_const
  | cons p l ih =>
    exact (continuous_const.add (continuous_const.mul (continuous_signal i p.2))).mul ih

theorem tendsto_factors {x : Axis I N → ℝ} {P : ℕ → MvPolynomial (Axis I N) ℝ}
    {W : (I → Spin N) → ℂ} {M : ℝ} (h : Reads i x P W M) (hl : ∀ p ∈ l, p.2 none = 0) :
    Tendsto (fun m => eval (fun a => (x a : ℂ)) (factors l (map Complex.ofRealHom (P m)))) atTop
      (𝓝 (∫ σ, reading i l σ * W σ ∂prior I N)) := by
  induction l generalizing P W M with
  | nil =>
    have hr (m : ℕ) : eval (fun a => (x a : ℂ)) (map Complex.ofRealHom (P m)) =
        (eval x (P m) : ℂ) := by rw [eval_map, eval₂_ofReal]
    simpa only [factors, hr, reading, List.map_nil, List.prod_nil, one_mul] using h.tendsto
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.forall_mem_cons.mp hl
    have h1 := (ih h hl).add ((ih (h.differentiate hp) hl).const_mul p.1)
    have hi {V : (I → Spin N) → ℂ} (hV : Continuous V) : Integrable V (prior I N) :=
      hV.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hr := continuous_reading i l
    rw [← integral_const_mul, ← integral_add (hi (V := fun σ => reading i l σ * W σ) (hr.mul h.1))
      (hi (V := fun σ => p.1 * (reading i l σ * (signal i p.2 σ * W σ)))
        (continuous_const.mul (hr.mul (h.differentiate hp).1)))] at h1
    convert h1 using 2
    · rw [factors, slant_map, factors_linear, map_add, map_mul, eval_C]
    · refine integral_congr_ae (.of_forall fun σ => ?_)
      simp only [reading, List.map_cons, List.prod_cons]
      ring

/-- The lower bound for strictly causal directions. -/
theorem reading_future (h : Admits i H) [Nonempty I]
    (hl : ∀ p ∈ l, 0 < p.1.im ∧ p.2 ∈ future I i) :
    (l.map fun p => p.1.im / ‖p.1‖).prod * partition H ≤
      ‖∫ σ, reading i l σ * (Real.exp (H σ) : ℂ) ∂prior I N‖ := by
  obtain ⟨hc, x, P, M, r, _, hp, hr⟩ := h
  have he : (∫ σ, (Real.exp (H σ + r) : ℂ) ∂prior I N) = ((Real.exp r * partition H : ℝ) : ℂ) := by
    rw [show (∫ σ, (Real.exp (H σ + r) : ℂ) ∂prior I N) =
      ((∫ σ, Real.exp (H σ + r) ∂prior I N : ℝ) : ℂ) from integral_ofReal, partition,
      ← integral_const_mul]
    simp only [Real.exp_add, mul_comm (Real.exp r)]
  have hs : (∫ σ, reading i l σ * (Real.exp (H σ + r) : ℂ) ∂prior I N) =
      (Real.exp r : ℂ) * ∫ σ, reading i l σ * (Real.exp (H σ) : ℂ) ∂prior I N := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [Real.exp_add, Complex.ofReal_mul]
    ring
  have h3 := le_of_tendsto_of_tendsto (hr.tendsto.norm.const_mul
    (l.map fun p => p.1.im / ‖p.1‖).prod) (tendsto_factors hr fun p hp => (hl p hp).2.1).norm (by
      filter_upwards [eventually_gt_atTop 0] with m hm
      have ho : Open i (map Complex.ofRealHom (P m)) := fun z f hf hz => by
        rw [eval_map]
        exact nonzero_tube (hp m hm).1 ((hp m hm).2 _ hf) z hz
      have hb := factors_bound ho hl x
      rwa [eval_map, eval₂_ofReal] at hb)
  rw [he, hs, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg (Real.exp_pos r).le (StatisticalMechanics.LeeYang.partition_pos hc).le),
    Real.norm_of_nonneg (Real.exp_pos r).le, mul_left_comm] at h3
  exact le_of_mul_le_mul_left h3 (Real.exp_pos r)

theorem continuous_adjusted (i : Fin N) (u : Axis I N → ℝ) (l : List (ℂ × (Axis I N → ℝ))) :
    Continuous fun p : ℝ × (I → Spin N) =>
      reading i (l.map fun q => (q.1, adjust u p.1 q.2)) p.2 := by
  induction l with
  | nil => exact continuous_const
  | cons q l ih =>
    have hq : Continuous fun p : ℝ × (I → Spin N) => 1 + q.1 * signal i (adjust u p.1 q.2) p.2 :=
      continuous_const.add (continuous_const.mul (continuous_signal_adjust i u q.2))
    exact hq.mul ih

/-- The lower bound for all causal directions. -/
theorem reading_causal (h : Admits i H) [Nonempty I]
    (hl : ∀ p ∈ l, 0 < p.1.im ∧ p.2 ∈ causal I i) :
    (l.map fun p => p.1.im / ‖p.1‖).prod * partition H ≤
      ‖∫ σ, reading i l σ * (Real.exp (H σ) : ℂ) ∂prior I N‖ := by
  let u := beam (fun _ : I => 1) i
  have hu : u ∈ future I i := future_beam i (fun _ => one_pos)
  let L (e : ℝ) := l.map fun q => (q.1, adjust u e q.2)
  have hc : Continuous fun e : ℝ =>
      ‖∫ σ, reading i (L e) σ * (Real.exp (H σ) : ℂ) ∂prior I N‖ := by
    have hf : Continuous fun p : ℝ × (I → Spin N) =>
        reading i (L p.1) p.2 * (Real.exp (H p.2) : ℂ) := (continuous_adjusted i u l).mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (h.1.comp continuous_snd)))
    have hi := continuous_parametric_integral_of_continuous (μ := prior I N)
      (f := fun (e : ℝ) σ => reading i (L e) σ * (Real.exp (H σ) : ℂ)) hf isCompact_univ
    simp only [Measure.restrict_univ] at hi
    exact hi.norm
  have h0 : L 0 = l := by simp [L, adjust]
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [h0] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have hb := reading_future h (l := L e) fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨(hl q hq).1, causal_add_future (hl q hq).2 (future_smul hu he)⟩
  simpa only [L, List.map_map, Function.comp_def] using hb

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source
end
