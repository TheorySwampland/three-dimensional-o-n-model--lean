module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The calculus of moderate.md, section 6, items 2 and 3, for one finite volume.
The level `M`, the excess `A` and the spread `S` enter only through the differential
inequalities and the variance estimate. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure

open Set

/-- A function whose derivative is bounded by the derivative of another one. -/
theorem sub_le_of_deriv {f g f' g' : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hf : ContinuousOn f (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hf' : ∀ x ∈ Ioo p q, HasDerivAt f (f' x) x) (hg' : ∀ x ∈ Ioo p q, HasDerivAt g (g' x) x)
    (h : ∀ x ∈ Ioo p q, f' x ≤ g' x) : f q - f p ≤ g q - g p := by
  have := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc p q) (hf.sub hg)
    (f' := fun x => f' x - g' x)
    (fun x hx => ((hf' x (by simpa using hx)).sub (hg' x (by simpa using hx))).hasDerivWithinAt)
    (fun x hx => sub_nonpos.mpr (h x (by simpa using hx)))
  have := this (left_mem_Icc.mpr hpq) (right_mem_Icc.mpr hpq) hpq
  simp only [Pi.sub_apply] at this
  linarith

/-- The largest level which is compatible with a self-consistent bound. -/
theorem quartic_le {A m u c : ℝ} (hu : 0 < u) (hc : 1 ≤ c) (hA : m ^ 4 ≤ A)
    (h : A ≤ c * (u ^ 4 + u ^ 3 * m)) : A ≤ c * (1 + 2 * c) * u ^ 4 := by
  have hmu : m ≤ 2 * c * u := by
    by_contra hn
    push Not at hn
    have hum : u ≤ m := by nlinarith
    have hm0 : 0 < m := hu.trans_le hum
    have h1 : m ^ 4 ≤ 2 * c * u ^ 3 * m := by
      have : u ^ 4 ≤ u ^ 3 * m := by
        rw [pow_succ]
        gcongr
      nlinarith
    have h2 : m ^ 3 ≤ 2 * c * u ^ 3 := le_of_mul_le_mul_right (by linarith) hm0
    have h3 : (2 * c * u) ^ 3 < m ^ 3 := pow_lt_pow_left₀ hn (by positivity) (by norm_num)
    have h4 : 2 * c ≤ (2 * c) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have h5 : 2 * c * u ^ 3 ≤ (2 * c) ^ 3 * u ^ 3 := by gcongr
    rw [mul_pow] at h3
    linarith
  calc
    A ≤ c * (u ^ 4 + u ^ 3 * (2 * c * u)) := h.trans (by gcongr)
    _ = _ := by ring

/-- The root of the variance estimate. -/
theorem sqrt_bound {B K v m ε : ℝ} (hK : 0 ≤ K) (hv : 0 < v) (hm : 0 ≤ m) (hε : 0 ≤ ε)
    (h : B ≤ K * (v ^ 8 * (1 + (m / v) ^ 2)) + ε) :
    √B ≤ √K * (v ^ 4 + v ^ 3 * m) + √ε := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : v ^ 8 * (1 + (m / v) ^ 2) = v ^ 8 + v ^ 6 * m ^ 2 := by field_simp
  have h2 : 0 ≤ √K * (v ^ 4 + v ^ 3 * m) * √ε := by positivity
  have h3 : 0 ≤ K * (v ^ 7 * m) := by positivity
  calc
    B ≤ K * (v ^ 8 + v ^ 6 * m ^ 2) + ε := h1 ▸ h
    _ ≤ √K ^ 2 * (v ^ 4 + v ^ 3 * m) ^ 2 + 2 * (√K * (v ^ 4 + v ^ 3 * m) * √ε) + √ε ^ 2 := by
      rw [Real.sq_sqrt hK, Real.sq_sqrt hε]
      nlinarith
    _ = _ := by ring

/-- The growth of the excess `A` from the last field where `M` is at most the square
of the scale. -/
theorem excess_field {M A A' S : ℝ → ℝ} {n K u₀ h₀ h u ε : ℝ} (hn : 0 ≤ n) (hK : 0 ≤ K)
    (hε : 0 ≤ ε) (hh₀ : 0 < h₀) (hh : h₀ ≤ h) (hh1 : h ≤ 1) (hu : 0 < u) (hu₀ : u ≤ u₀)
    (hM : Continuous M) (hMm : Monotone M) (hM0 : ∀ t ∈ Icc h₀ h, 0 ≤ M t)
    (hA : ∀ t, HasDerivAt A (A' t) t)
    (hA' : ∀ t ∈ Icc h₀ h, |A' t| ≤ n * √(t * M t * S t) / t)
    (hlow : ∀ t ∈ Icc h₀ h, M t ^ 4 ≤ A t) (hup : ∀ t ∈ Icc h₀ h, A t ≤ M t ^ 2)
    (hv : ∀ t ∈ Icc h₀ h, ∀ v : ℝ, 0 < v → v ≤ u₀ → v ^ 23 = t * M t → v ^ 2 ≤ 4 * M t →
      t * M t * S t ≤ K * (v ^ 8 * (1 + (M t / v) ^ 2)) + ε)
    (hhu : u ^ 23 = h * M h) (hst : M h₀ ≤ u ^ 2) (hεu : n * √ε * Real.log (1 / h₀) ≤ u ^ 4) :
    A h ≤ (2 + 8 * n * √K) * (1 + 2 * (2 + 8 * n * √K)) * u ^ 4 := by
  have hh0 : 0 < h := hh₀.trans_le hh
  let r (t : ℝ) : ℝ := (t * M t) ^ (1 / 23 : ℝ)
  have hr23 (t : ℝ) (ht : t ∈ Icc h₀ h) : r t ^ 23 = t * M t := by
    have : 0 ≤ t * M t := mul_nonneg (hh₀.le.trans ht.1) (hM0 t ht)
    rw [← Real.rpow_natCast, ← Real.rpow_mul this]
    norm_num
  have hr0 (t : ℝ) (ht : t ∈ Icc h₀ h) : 0 ≤ r t :=
    Real.rpow_nonneg (mul_nonneg (hh₀.le.trans ht.1) (hM0 t ht)) _
  have hrc : Continuous r := (continuous_id.mul hM).rpow_const fun _ => .inr (by norm_num)
  have hru (t : ℝ) (ht : t ∈ Icc h₀ h) : r t ≤ (t / h) ^ (1 / 23 : ℝ) * u := by
    have ht0 : 0 < t := hh₀.trans_le ht.1
    refine le_of_pow_le_pow_left₀ (n := 23) (by norm_num) (by positivity) ?_
    rw [hr23 t ht, mul_pow, hhu, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have h1 : (t / h) ^ (1 / 23 * (23 : ℕ) : ℝ) = t / h := by norm_num
    rw [h1]
    calc
      t * M t ≤ t * M h := mul_le_mul_of_nonneg_left (hMm ht.2) ht0.le
      _ = _ := by field_simp
  obtain ⟨p, hp, hpA, hpr⟩ : ∃ p ∈ Icc h₀ h, A p ≤ u ^ 4 ∧ ∀ t ∈ Ioo p h, r t ^ 2 < M t := by
    let P : Set ℝ := {t | t ∈ Icc h₀ h ∧ M t ≤ r t ^ 2}
    by_cases hP : P.Nonempty
    · have hPc : IsCompact P := isCompact_Icc.inter_right (isClosed_le hM (hrc.pow 2))
      obtain ⟨p, hp, hmax⟩ := hPc.exists_isGreatest hP
      refine ⟨p, hp.1, ?_, fun t ht => ?_⟩
      · have h1 : r p ≤ u := (hru p hp.1).trans (mul_le_of_le_one_left hu.le
          (Real.rpow_le_one (div_nonneg (hh₀.le.trans hp.1.1) hh0.le)
            ((div_le_one hh0).mpr hp.1.2) (by norm_num)))
        calc
          A p ≤ M p ^ 2 := hup p hp.1
          _ ≤ (r p ^ 2) ^ 2 := pow_le_pow_left₀ (hM0 p hp.1) hp.2 2
          _ = r p ^ 4 := by ring
          _ ≤ u ^ 4 := pow_le_pow_left₀ (hr0 p hp.1) h1 4
      · by_contra hn
        exact absurd (hmax ⟨⟨hp.1.1.trans ht.1.le, ht.2.le⟩, not_lt.mp hn⟩) (not_le.mpr ht.1)
    · refine ⟨h₀, ⟨le_rfl, hh⟩, ?_, fun t ht => ?_⟩
      · calc
          A h₀ ≤ M h₀ ^ 2 := hup h₀ ⟨le_rfl, hh⟩
          _ ≤ (u ^ 2) ^ 2 := pow_le_pow_left₀ (hM0 h₀ ⟨le_rfl, hh⟩) hst 2
          _ = u ^ 4 := by ring
      · by_contra hn
        exact hP ⟨t, ⟨ht.1.le, ht.2.le⟩, not_lt.mp hn⟩
  have hp0 : 0 < p := hh₀.trans_le hp.1
  let W : ℝ := √K * (u ^ 4 + u ^ 3 * M h)
  have hW : 0 ≤ W := by
    have := hM0 h ⟨hh, le_rfl⟩
    positivity
  let g (t : ℝ) : ℝ := n * W * (23 / 3) * (t / h) ^ (3 / 23 : ℝ) + n * √ε * Real.log t
  have hg (t : ℝ) (ht : 0 < t) :
      HasDerivAt g (n * W * (t / h) ^ (3 / 23 : ℝ) / t + n * √ε / t) t := by
    have h1 := (((hasDerivAt_id t).div_const h).rpow_const (p := (3 / 23 : ℝ))
      (.inl (by simp only [id]; positivity))).const_mul (n * W * (23 / 3))
    refine (h1.add ((Real.hasDerivAt_log ht.ne').const_mul (n * √ε))).congr_deriv ?_
    simp only [id]
    rw [Real.rpow_sub_one (by positivity)]
    field_simp
  have hmain := sub_le_of_deriv (f := A) (g := g) hp.2
    (fun t _ => (hA t).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (hp0.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t _ => hA t) (fun t ht => hg t (hp0.trans ht.1)) (fun t ht => by
      have ht0 : 0 < t := hp0.trans ht.1
      have hti : t ∈ Icc h₀ h := ⟨hp.1.trans ht.1.le, ht.2.le⟩
      have hMt : 0 < M t := (sq_nonneg _).trans_lt (hpr t ht)
      have hrt : 0 < r t := Real.rpow_pos_of_pos (mul_pos ht0 hMt) _
      let q := (t / h) ^ (1 / 23 : ℝ)
      have hq0 : 0 ≤ q := by positivity
      have hq1 : q ≤ 1 := Real.rpow_le_one (by positivity) ((div_le_one hh0).mpr ht.2.le)
        (by norm_num)
      have hq3 : q ^ 3 = (t / h) ^ (3 / 23 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have hrq : r t ≤ q * u := hru t hti
      have hB := sqrt_bound hK hrt hMt.le hε (hv t hti (r t) hrt
        ((hrq.trans (mul_le_of_le_one_left hu.le hq1)).trans hu₀) (hr23 t hti)
          (by linarith [hpr t ht]))
      have hsum : √K * (r t ^ 4 + r t ^ 3 * M t) ≤ W * q ^ 3 := by
        have h1 : r t ^ 4 ≤ q ^ 3 * u ^ 4 := by
          calc
            r t ^ 4 ≤ (q * u) ^ 4 := pow_le_pow_left₀ hrt.le hrq 4
            _ = q ^ 3 * u ^ 4 * q := by ring
            _ ≤ _ := mul_le_of_le_one_right (by positivity) hq1
        have h2 : r t ^ 3 * M t ≤ q ^ 3 * (u ^ 3 * M h) := by
          calc
            r t ^ 3 * M t ≤ (q * u) ^ 3 * M h :=
              mul_le_mul (pow_le_pow_left₀ hrt.le hrq 3) (hMm ht.2.le) hMt.le (by positivity)
            _ = _ := by ring
        calc
          _ ≤ √K * (q ^ 3 * u ^ 4 + q ^ 3 * (u ^ 3 * M h)) := by gcongr
          _ = _ := by simp only [W]; ring
      calc
        A' t ≤ n * √(t * M t * S t) / t := (le_abs_self _).trans (hA' t hti)
        _ ≤ n * (W * q ^ 3 + √ε) / t := by gcongr; exact hB.trans (by gcongr)
        _ = _ := by rw [hq3]; ring)
  have hg1 : g h - g p ≤ 8 * n * W + u ^ 4 := by
    have h1 : (h / h) ^ (3 / 23 : ℝ) = 1 := by rw [div_self hh0.ne', Real.one_rpow]
    have h2 : 0 ≤ n * W * (23 / 3) * (p / h) ^ (3 / 23 : ℝ) := by positivity
    have h3 : Real.log h - Real.log p ≤ Real.log (1 / h₀) := by
      rw [one_div, Real.log_inv]
      linarith [Real.log_nonpos hh0.le hh1, Real.log_le_log hh₀ hp.1]
    have h4 : n * √ε * (Real.log h - Real.log p) ≤ n * √ε * Real.log (1 / h₀) := by gcongr
    have h5 : 0 ≤ n * W := by positivity
    simp only [g]
    rw [h1]
    linarith
  refine quartic_le hu ?_ (hlow h ⟨hh, le_rfl⟩) ?_
  · linarith [show 0 ≤ 8 * n * √K by positivity]
  · have h6 : 0 ≤ u ^ 3 * M h := mul_nonneg (by positivity) (hM0 h ⟨hh, le_rfl⟩)
    calc
      A h ≤ 2 * u ^ 4 + 8 * n * W := by linarith
      _ ≤ _ := by simp only [W]; linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure
end
