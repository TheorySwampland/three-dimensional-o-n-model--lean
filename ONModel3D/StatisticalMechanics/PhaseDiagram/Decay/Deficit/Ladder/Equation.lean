module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Estimate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Mean

/-! The equations of the observed tables: a single column with a reading of the
configuration, positive/single.md (5), and the pairs of columns under the larger
density, positive/companion.md (3). The only error is cubic in the size of a report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open MeasureTheory Finset Table.Partition Table.Partition.Series
open Report (Record Known sign Same)

variable {Ω J : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)
  [Fintype J] [DecidableEq J]

namespace Walk

/-- The moments of the slots with a reading `F`. -/
def moments (E : (Ω → ℝ) → ℝ) (F : Ω → ℝ) (f : J → Ω → ℝ) : Series J ℝ :=
  fun B => E fun ω => F ω * ∏ i ∈ B, f i ω

/-- The column with the reading `F`, the cumulants in `p` of the posterior removed. -/
def column (p : Finset J → Prop) [DecidablePred p] (F : Ω → ℝ) (f : J → Ω → ℝ) (k : ℕ)
    (ξ : Record K) : Series J ℝ :=
  corrected p (moments (T.mean k ξ) (fun _ => 1) f) (moments (T.mean k ξ) F f)

/-- The table under the larger density, the cumulants in `p` of the posterior removed. -/
def double (p : Finset J → Prop) [DecidablePred p] (F : Ω → ℝ) (f : J → Ω → ℝ) (k : ℕ)
    (ξ : Record K) : Series J ℝ :=
  corrected p (moments (T.mean k ξ) (fun _ => 1) f) (moments (T.wide k ξ) F f)

variable {T} {F : Ω → ℝ} {f : J → Ω → ℝ} {A : ℝ} {k : ℕ} {ξ : Record K}

omit [DecidableEq J] in
/-- Bounded slots cost a power of their bound. -/
theorem mean_abs_le (hA : 1 ≤ A) (hF : Tame μ F) (hf : ∀ i, Tame μ (f i)) (hfA : ∀ i ω, |f i ω| ≤ A)
    {w : Ω → ℝ} (hw : Integrable w μ) (h0 : ∀ ω, 0 ≤ w ω) {z : ℝ} (hz : 0 ≤ z) :
    ell (moments (fun G => (∫ ω, w ω * G ω ∂μ) / z) F f) ≤
      Fintype.card (Finset J) * A ^ Fintype.card J * ((∫ ω, w ω * |F ω| ∂μ) / z) := by
  have hF' : Tame μ fun ω => |F ω| := by
    obtain ⟨h1,B,h2⟩ := hF
    exact ⟨h1.norm, B, fun ω => by rw [abs_abs]; exact h2 ω⟩
  have h1 (B : Finset J) : |moments (fun G => (∫ ω, w ω * G ω ∂μ) / z) F f B| ≤
      A ^ Fintype.card J * ((∫ ω, w ω * |F ω| ∂μ) / z) := by
    rw [moments, abs_div, abs_of_nonneg hz, ← mul_div_assoc, ← integral_const_mul]
    refine div_le_div_of_nonneg_right ((abs_integral_le_integral_abs).trans
      (integral_mono ((hF.mul (Tame.prod B hf)).integrable hw).abs
        ((hF'.integrable hw).const_mul _) fun ω => ?_)) hz
    simp only [abs_mul, abs_of_nonneg (h0 ω)]
    rw [mul_left_comm (A ^ _)]
    refine mul_le_mul_of_nonneg_left ?_ (h0 ω)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_prod]
    calc ∏ i ∈ B, |f i ω| ≤ ∏ _i ∈ B, A := prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hfA i ω
      _ = A ^ #B := prod_const _
      _ ≤ _ := pow_le_pow_right₀ hA (card_le_univ B)
  calc _ ≤ ∑ _B : Finset J, A ^ Fintype.card J * ((∫ ω, w ω * |F ω| ∂μ) / z) :=
        sum_le_sum fun B _ => h1 B
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]

theorem mean_one (h : T.mass k ξ ≠ 0) : T.mean k ξ (fun _ => 1) = 1 := by
  rw [mean]; simp only [mul_one]; exact div_self h

omit [Fintype J] in
theorem corrected_sub (p : Finset J → Prop) [DecidablePred p] (M N N' : Series J ℝ) :
    corrected p M (N - N') = corrected p M N - corrected p M N' := mul_sub _ _ _

omit [Fintype J] in
theorem moments_succ (k : Fin K) (h : T.mass k.val ξ ≠ 0) (h' : T.mass (k.val+1) ξ ≠ 0)
    (hF : Tame μ F) (hf : ∀ i, Tame μ (f i)) : moments (T.mean (k.val+1) ξ) F f =
      after (sign (ξ k)) (T.drift k ξ) (moments (T.mean k.val ξ) F f)
        (moments (T.mean k.val ξ) (fun ω => T.signal k ξ ω * F ω) f) := by
  ext B
  rw [after, const_mul_apply, Series.add_apply, const_mul_apply]
  refine (T.mean_succ k h h' (hF.mul (Tame.prod B hf))).trans ?_
  simp only [moments, mul_assoc]

omit [Fintype J] in
theorem moments_wide_succ (k : Fin K) (h : T.mass k.val ξ ≠ 0) (h' : T.mass (k.val+1) ξ ≠ 0)
    (hF : Tame μ F) (hf : ∀ i, Tame μ (f i)) : moments (T.wide (k.val+1) ξ) F f =
      after (sign (ξ k)) (T.drift k ξ) (moments (T.wide k.val ξ) F f)
        (moments (T.wide k.val ξ) (fun ω => T.raw k ξ ω * F ω) f) -
          moments (T.lost k ξ) F f := by
  ext B
  rw [Series.sub_apply, after, const_mul_apply, Series.add_apply, const_mul_apply]
  refine (T.wide_succ k h h' (hF.mul (Tame.prod B hf))).trans ?_
  simp only [moments, mul_assoc]

/-- The size of the signal in the posterior. -/
def push (T : Walk μ K) (k : Fin K) (ξ : Record K) : ℝ := T.mean k.val ξ fun ω => |T.signal k ξ ω|

/-- The size of the signal in the larger density. -/
def rawPush (T : Walk μ K) (k : Fin K) (ξ : Record K) : ℝ := T.wide k.val ξ fun ω => |T.raw k ξ ω|

omit [MeasurableSpace Ω] [Fintype J] [DecidableEq J] in
theorem moments_empty (E : (Ω → ℝ) → ℝ) (F : Ω → ℝ) (f : J → Ω → ℝ) :
    moments E F f ∅ = E F := by simp only [moments, prod_empty, mul_one]

theorem Tame.abs (hF : Tame μ F) : Tame μ fun ω => |F ω| := by
  obtain ⟨h1,B,h2⟩ := hF
  exact ⟨h1.norm, B, fun ω => by rw [abs_abs]; exact h2 ω⟩

theorem ratio_mono {w F G : Ω → ℝ} (hw : Integrable w μ) (h0 : ∀ ω, 0 ≤ w ω) {z : ℝ} (hz : 0 ≤ z)
    (hF : Tame μ F) (hG : Tame μ G) (h : ∀ ω, F ω ≤ G ω) :
    (∫ ω, w ω * F ω ∂μ) / z ≤ (∫ ω, w ω * G ω ∂μ) / z :=
  div_le_div_of_nonneg_right (integral_mono (hF.integrable hw) (hG.integrable hw) fun ω =>
    mul_le_mul_of_nonneg_left (h ω) (h0 ω)) hz

theorem abs_drift_le (k : Fin K) (ξ : Record K) : |T.drift k ξ| ≤ T.push k ξ := by
  rw [drift, mean, push, mean, abs_div, abs_of_nonneg (T.mass_nonneg _ _)]
  refine div_le_div_of_nonneg_right ((abs_integral_le_integral_abs).trans_eq ?_)
    (T.mass_nonneg _ _)
  exact integral_congr_ae (ae_of_all _ fun ω => by
    simp only [abs_mul, abs_of_nonneg (T.density_nonneg _ _ _)])

/-- The equation of a single column, positive/single.md (5). -/
theorem column_step (p : Finset J → Prop) [DecidablePred p] (hp : Hereditary p) (hA : 1 ≤ A) :
    ∃ C, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)
      {F : Ω → ℝ} {f : J → Ω → ℝ}, Tame μ F → (∀ ω, |F ω| ≤ 1) → (∀ i, Tame μ (f i)) →
        (∀ i ω, |f i ω| ≤ A) → ∀ (k : Fin K) (ξ : Record K), T.mass k.val ξ ≠ 0 →
          T.mass (k.val+1) ξ ≠ 0 → C * T.push k ξ ≤ 1/4 →
            ell (T.column p F f (k.val+1) ξ - (T.column p F f k.val ξ +
              const (sign (ξ k) - T.drift k ξ) *
                noiseTerm p (T.drift k ξ) (moments (T.mean k.val ξ) (fun _ => 1) f)
                  (moments (T.mean k.val ξ) (T.signal k ξ) f) (moments (T.mean k.val ξ) F f)
                  (moments (T.mean k.val ξ) (fun ω => T.signal k ξ ω * F ω) f) -
              driftTerm p (T.drift k ξ) (moments (T.mean k.val ξ) (fun _ => 1) f)
                  (moments (T.mean k.val ξ) (T.signal k ξ) f) (moments (T.mean k.val ξ) F f)
                  (moments (T.mean k.val ξ) (fun ω => T.signal k ξ ω * F ω) f))) ≤
              C * T.push k ξ ^ 3 := by
  let C₁ : ℝ := Fintype.card (Finset J) * A ^ Fintype.card J
  have hC₁ : 1 ≤ C₁ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Fintype.card_pos) (one_le_pow₀ hA)
  obtain ⟨C,hC,h⟩ := table_estimate p hp hC₁
  refine ⟨16*C, by positivity, fun {Ω _ μ K} T {F f} hF hF1 hf hfA k ξ hm hm' hs => ?_⟩
  have hw := T.density_integrable k.val ξ
  have h0 := T.density_nonneg k.val ξ
  have hz := T.mass_nonneg k.val ξ
  have hpush : 0 ≤ T.push k ξ := (abs_nonneg _).trans (abs_drift_le k ξ)
  have h1 := mean_one hm
  have h2 : ell (moments (T.mean k.val ξ) (fun _ => 1) f) ≤ C₁ := by
    refine (mean_abs_le hA (Tame.const 1) hf hfA hw h0 hz).trans_eq ?_
    simp only [abs_one]
    exact (congrArg (C₁ * ·) h1).trans (mul_one C₁)
  have h3 : ell (moments (T.mean k.val ξ) (T.signal k ξ) f) ≤ C₁ * T.push k ξ :=
    mean_abs_le hA (T.tame_signal k ξ) hf hfA hw h0 hz
  have h4 : ell (moments (T.mean k.val ξ) F f) ≤ C₁ * 1 := by
    refine (mean_abs_le hA hF hf hfA hw h0 hz).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact (ratio_mono hw h0 hz hF.abs (Tame.const 1) hF1).trans_eq h1
  have h5 : ell (moments (T.mean k.val ξ) (fun ω => T.signal k ξ ω * F ω) f) ≤
      C₁ * T.push k ξ := by
    refine (mean_abs_le hA ((T.tame_signal k ξ).mul hF) hf hfA hw h0 hz).trans
      (mul_le_mul_of_nonneg_left ?_ (by linarith))
    refine ratio_mono hw h0 hz ((T.tame_signal k ξ).mul hF).abs (T.tame_signal k ξ).abs fun ω => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hF1 ω)
  have hy : sign (ξ k) ^ 2 = 1 := by rw [sq, Report.sign_mul_self]
  have h6 := h (y := sign (ξ k)) (ρ := T.drift k ξ) hy ((moments_empty _ _ _).trans h1) (moments_empty _ _ _)
    h2 h3 (abs_drift_le k ξ) h4 h5 hpush zero_le_one (by linarith)
  have h7 := moments_succ (T := T) k hm hm' (Tame.const 1) hf
  simp only [mul_one] at h7
  rw [column, column, h7, moments_succ k hm hm' hF hf]
  refine h6.trans_eq ?_
  ring

/-- The equation of a pair of columns under the larger density, positive/companion.md (3).
The part `lost` is a positive functional of the corrected tables. -/
theorem double_step (p : Finset J → Prop) [DecidablePred p] (hp : Hereditary p) (hA : 1 ≤ A) :
    ∃ C, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)
      {f : J → Ω → ℝ}, (∀ i, Tame μ (f i)) →
        (∀ i ω, |f i ω| ≤ A) → ∀ (k : Fin K) (ξ : Record K), T.mass k.val ξ ≠ 0 →
          T.mass (k.val+1) ξ ≠ 0 → C * (T.push k ξ + T.rawPush k ξ) ≤ 1/4 →
            ell (T.double p (fun _ => 1) f (k.val+1) ξ +
              corrected p (moments (T.mean (k.val+1) ξ) (fun _ => 1) f)
                (moments (T.lost k ξ) (fun _ => 1) f) - (T.double p (fun _ => 1) f k.val ξ +
              const (sign (ξ k) - T.drift k ξ) *
                noiseTerm p (T.drift k ξ) (moments (T.mean k.val ξ) (fun _ => 1) f)
                  (moments (T.mean k.val ξ) (T.signal k ξ) f)
                  (moments (T.wide k.val ξ) (fun _ => 1) f)
                  (moments (T.wide k.val ξ) (T.raw k ξ) f) -
              driftTerm p (T.drift k ξ) (moments (T.mean k.val ξ) (fun _ => 1) f)
                  (moments (T.mean k.val ξ) (T.signal k ξ) f)
                  (moments (T.wide k.val ξ) (fun _ => 1) f)
                  (moments (T.wide k.val ξ) (T.raw k ξ) f))) ≤
              C * ((T.push k ξ + T.rawPush k ξ) ^ 3 * (1 + T.wide k.val ξ fun _ => 1)) := by
  let C₁ : ℝ := Fintype.card (Finset J) * A ^ Fintype.card J
  have hC₁ : 1 ≤ C₁ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Fintype.card_pos) (one_le_pow₀ hA)
  obtain ⟨C,hC,h⟩ := table_estimate p hp hC₁
  refine ⟨C, hC, fun {Ω _ μ K} T {f} hf hfA k ξ hm hm' hs => ?_⟩
  have hw := T.density_integrable k.val ξ
  have h0 := T.density_nonneg k.val ξ
  have hw' := T.shadow_integrable k.val ξ
  have h0' := T.shadow_nonneg k.val ξ
  have hz := T.mass_nonneg k.val ξ
  have h1 := mean_one hm
  have h2 : ell (moments (T.mean k.val ξ) (fun _ => 1) f) ≤ C₁ := by
    refine (mean_abs_le hA (Tame.const 1) hf hfA hw h0 hz).trans_eq ?_
    simp only [abs_one]
    exact (congrArg (C₁ * ·) h1).trans (mul_one C₁)
  have h3 : ell (moments (T.mean k.val ξ) (T.signal k ξ) f) ≤ C₁ * T.push k ξ :=
    mean_abs_le hA (T.tame_signal k ξ) hf hfA hw h0 hz
  have h4 : ell (moments (T.wide k.val ξ) (fun _ => 1) f) ≤ C₁ * T.wide k.val ξ fun _ => 1 := by
    have h := mean_abs_le hA (Tame.const 1) hf hfA hw' h0' hz
    simp only [abs_one] at h
    exact h
  have h5 : ell (moments (T.wide k.val ξ) (T.raw k ξ) f) ≤ C₁ * T.rawPush k ξ :=
    mean_abs_le hA (T.tame_raw k ξ) hf hfA hw' h0' hz
  have hn : 0 ≤ T.wide k.val ξ fun _ => 1 :=
    div_nonneg (integral_nonneg fun ω => mul_nonneg (h0' ω) zero_le_one) hz
  have hr : 0 ≤ T.rawPush k ξ :=
    div_nonneg (integral_nonneg fun ω => mul_nonneg (h0' ω) (abs_nonneg _)) hz
  have hy : sign (ξ k) ^ 2 = 1 := by rw [sq, Report.sign_mul_self]
  have h6 := h (y := sign (ξ k)) (ρ := T.drift k ξ) hy ((moments_empty _ _ _).trans h1) (moments_empty _ _ _)
    h2 h3 (abs_drift_le k ξ) h4 h5 hr hn hs
  have h7 := moments_succ (T := T) k hm hm' (Tame.const 1) hf
  have h8 := moments_wide_succ (T := T) k hm hm' (Tame.const 1) hf
  simp only [mul_one] at h7 h8
  refine le_trans (le_of_eq (congrArg ell ?_)) h6
  rw [double, double, h8, h7, corrected_sub, sub_add_cancel]

end Walk

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end
