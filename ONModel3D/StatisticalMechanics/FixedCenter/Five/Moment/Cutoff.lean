module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Polynomial

/-! Separate the inverse moment above and below a prescribed radius. On the
retained set one may use either the worst value of the weight or a polynomial
envelope. Taking the better estimate avoids multiplying the tail by the degree
factor from Markov's inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open MeasureTheory Polynomial Set

def high (l r z : ℝ) : ℝ := if r ≤ z then z ^ (-l) else 0

theorem high_nonneg (l r : ℝ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ high l r z := by
  unfold high
  split
  · exact Real.rpow_nonneg hz _
  · exact le_rfl

theorem high_le {r l : ℝ} (hr : 0 < r) (hl : 0 ≤ l) (z : ℝ) : high l r z ≤ r ^ (-l) := by
  unfold high
  split
  · exact Real.rpow_le_rpow_of_nonpos hr (by assumption) (neg_nonpos.mpr hl)
  · positivity

theorem high_linear {r l z : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hl : 1 ≤ l) (hz : 0 ≤ z) :
    high l r z ≤ (r ^ (-l)) ^ 2 * z := by
  by_cases h : r ≤ z
  · have he : r⁻¹ ≤ r ^ (-l) := (Real.rpow_neg_one r).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge hr hr' (neg_le_neg hl))
    have h₁ : 1 ≤ r ^ (-l) * z := by
      exact (one_le_inv_mul₀ hr |>.mpr h).trans (mul_le_mul_of_nonneg_right he hz)
    rw [sq, mul_assoc]
    exact (high_le hr (zero_le_one.trans hl) z).trans (le_mul_of_one_le_right (by positivity) h₁)
  rw [high, ite_eq_right h]
  positivity

theorem high_split {r l z g e P : ℝ} (hr : 0 < r) (hl : 0 ≤ l) (hz : 0 ≤ z)
    (he : 0 ≤ e) (hP : 0 ≤ P) (hg : g ≤ P + e) :
    high l r z * g ≤ P * z ^ (-l) + r ^ (-l) * e := by
  have h₁ : high l r z ≤ z ^ (-l) := by
    unfold high
    split
    · exact le_rfl
    · exact Real.rpow_nonneg hz _
  refine (mul_le_mul_of_nonneg_left hg (high_nonneg _ _ hz)).trans ?_
  rw [mul_add, mul_comm _ P]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ hP) (mul_le_mul_of_nonneg_right (high_le hr hl _) he)

private theorem combine {A B W T X : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : 0 ≤ T)
    (hw : 1 ≤ W) (h₁ : X ≤ W * (A+B) + T * B) (h₂ : X ≤ T ^ 2 * A) :
    X ≤ W ^ 2 * A + 2*T*B := by
  rcases le_total T W with h | h
  · exact h₂.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht h 2) ha).trans
      (le_add_of_nonneg_right (by positivity)))
  · have hwa := mul_le_mul_of_nonneg_right (show W ≤ W ^ 2 by nlinarith) ha
    linarith only [h₁, hwa, mul_le_mul_of_nonneg_right h hb]

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {m K : ℕ} {C l r : ℝ} {Y : Ω → ℝ}
  {P : ℝ[X]} {G E : ℝ → ℝ}

/-- A nonnegative signal and an error envelope for its degree-`2K` approximation. -/
structure Signal (K : ℕ) (G E : ℝ → ℝ) : Prop where
  continuous : Continuous G
  error : Continuous E
  nonneg : ∀ z ∈ Icc (0:ℝ) 1, 0 ≤ G z
  approx : ∃ P : ℝ[X], P.natDegree ≤ K+K ∧ ∀ z ∈ Icc (0:ℝ) 1, |G z - P.eval z| ≤ E z

theorem Signal.error_nonneg (h : Signal K G E) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : 0 ≤ E z :=
  let ⟨_, _, he⟩ := h.approx
  (abs_nonneg _).trans (he z hz)

private theorem bound_polynomial (h : Radius μ Y m C) (hs : Signal K G E)
    (he : ∀ z ∈ Icc (0:ℝ) 1, |G z - P.eval z| ≤ E z) :
    (∫ x, Y x * |P.eval (Y x)| ∂μ) ≤
      (∫ x, Y x * G (Y x) ∂μ) + (∫ x, E (Y x) ∂μ) := by
  have hc := h.cont.mul (hs.continuous.comp h.cont)
  have hi : Integrable (fun x => Y x * G (Y x)) μ := hc.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have hj : Integrable (fun x => E (Y x)) μ := (hs.error.comp h.cont).integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  rw [← integral_add hi hj]
  refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (h.mem x).1 (abs_nonneg _))
    (hi.add hj) (.of_forall fun x => ?_)
  have hg := hs.nonneg _ (h.mem x)
  have hb : |P.eval (Y x)| ≤ G (Y x) + E (Y x) := by
    have ha := abs_sub_abs_le_abs_sub (P.eval (Y x)) (G (Y x))
    rw [abs_of_nonneg hg, abs_sub_comm] at ha
    linarith only [he _ (h.mem x), ha]
  refine (mul_le_mul_of_nonneg_left hb (h.mem x).1).trans ?_
  rw [mul_add]
  exact add_le_add_right (mul_le_of_le_one_left (hs.error_nonneg (h.mem x)) (h.mem x).2) _

def multiplier (C l : ℝ) (m : ℕ) := 1 + markovFactor m * inverseFactor C l

theorem multiplier_ge {C l : ℝ} (hc : 0 < C) (hl : l < 2) (m : ℕ) : 1 ≤ multiplier C l m :=
  le_add_of_nonneg_right (mul_nonneg (markovFactor_pos m).le (inverseFactor_pos hc hl).le)

/-- Inverse moment of a signal above the radius cutoff. -/
theorem Radius.high_bound (h : Radius μ Y m C) (hc : 0 < C) (hs : Signal K G E)
    (hl : 1 ≤ l) (hl' : l < 2) (hr : 0 < r) (hr' : r ≤ 1) :
    (∫ x, high l r (Y x) * G (Y x) ∂μ) ≤
      (multiplier C l m * (1+(K:ℝ)) ^ (2*(m+1))) ^ 2 * (∫ x, Y x * G (Y x) ∂μ) +
        2 * r ^ (-l) * (∫ x, E (Y x) ∂μ) := by
  let A := ∫ x, Y x * G (Y x) ∂μ
  let B := ∫ x, E (Y x) ∂μ
  let F := markovFactor m * (1+(K:ℝ)) ^ (2*(m+1))
  have hA : 0 ≤ A := integral_nonneg fun x => mul_nonneg (h.mem x).1 (hs.nonneg _ (h.mem x))
  have hB : 0 ≤ B := integral_nonneg fun x => hs.error_nonneg (h.mem x)
  have hF : 0 ≤ F := mul_nonneg (markovFactor_pos m).le (by positivity)
  have hi := (h.cont.mul (hs.continuous.comp h.cont)).integrable_of_hasCompactSupport
    (μ := μ) (.of_compactSpace _)
  have hj : Integrable (fun x => E (Y x)) μ := (hs.error.comp h.cont).integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have hn (x) := mul_nonneg (high_nonneg l r (h.mem x).1) (hs.nonneg _ (h.mem x))
  refine combine hA hB (by positivity)
    (one_le_mul_of_one_le_of_one_le (multiplier_ge hc hl' m) (one_le_pow₀ (by simp))) ?_ ?_
  · obtain ⟨P, hp, he⟩ := hs.approx
    have hl0 := zero_le_one.trans hl
    obtain ⟨hi', hv⟩ := h.inverse hl0 hl'
    have hp' (x : Ω) : G (Y x) ≤ F * (A+B) + E (Y x) := by
      have h₁ := (h.polynomial hp (h.mem x)).trans
        (mul_le_mul_of_nonneg_left (bound_polynomial h hs he) hF)
      exact le_trans (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) (he _ (h.mem x))))
        (add_le_add_left ((le_abs_self _).trans h₁) _)
    have hw := integral_mono_of_nonneg (.of_forall hn)
      ((hi'.const_mul (F*(A+B))).add (hj.const_mul (r ^ (-l))))
      (.of_forall fun x => high_split hr hl0 (h.mem x).1 (hs.error_nonneg (h.mem x))
        (mul_nonneg hF (add_nonneg hA hB)) (hp' x))
    simp only [Pi.add_apply] at hw
    rw [integral_add (hi'.const_mul _) (hj.const_mul _), integral_const_mul, integral_const_mul] at hw
    refine hw.trans (add_le_add_left ?_ _)
    refine (mul_le_mul_of_nonneg_left hv (mul_nonneg hF (add_nonneg hA hB))).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by
      unfold F multiplier
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
      (add_nonneg hA hB)
  · refine (integral_mono_of_nonneg (.of_forall hn) (hi.const_mul ((r ^ (-l)) ^ 2))
      (.of_forall fun x => ?_)).trans_eq (integral_const_mul _ _)
    exact (mul_le_mul_of_nonneg_right (high_linear hr hr' hl (h.mem x).1)
      (hs.nonneg _ (h.mem x))).trans_eq (mul_assoc _ _ _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
