module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Growth
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The growth of the excess with the anisotropy at a fixed field, moderate.md, section 6,
item 3. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure

open Set

/-- The linear differential inequality on an interval of good points. -/
theorem excess_gronwall {D D' S : ℝ → ℝ} {n K C u p q : ℝ} (hn : 0 ≤ n) (hK : 0 ≤ K) (hu : 0 < u)
    (hC : 0 ≤ C) (hpq : p ≤ q) (hq : q - p ≤ u ^ 19)
    (hD : ∀ s, HasDerivAt D (D' s) s) (hD' : ∀ s ∈ Ioo p q, D' s ≤ n * S s)
    (hS : ∀ s ∈ Ioo p q, u ^ 19 * S s ≤ K * (u ^ 4 + D s)) (h0 : D p ≤ C * u ^ 4) :
    D q ≤ (C + 1) * Real.exp (n * K) * u ^ 4 := by
  let r := n * K / u ^ 19
  let f (s : ℝ) : ℝ := (D s + u ^ 4) * Real.exp (-(r * s))
  have hf (s : ℝ) : HasDerivAt f ((D' s - r * (D s + u ^ 4)) * Real.exp (-(r * s))) s := by
    have h1 : HasDerivAt (fun s : ℝ => -(r * s)) (-r) s := by
      simpa using ((hasDerivAt_id s).const_mul r).fun_neg
    exact (((hD s).add_const (u ^ 4)).mul h1.exp).congr_deriv (by ring)
  have h1 := sub_le_of_deriv (f := f) (g := fun _ => 0) (g' := fun _ => 0) hpq
    (fun s _ => (hf s).continuousAt.continuousWithinAt) continuousOn_const
    (fun s _ => hf s) (fun s _ => hasDerivAt_const s 0) (fun s hs => by
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
      have h2 : S s ≤ K * (u ^ 4 + D s) / u ^ 19 := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact hS s hs
      have h3 : D' s ≤ n * (K * (u ^ 4 + D s) / u ^ 19) :=
        (hD' s hs).trans (mul_le_mul_of_nonneg_left h2 hn)
      have h4 : n * (K * (u ^ 4 + D s) / u ^ 19) = r * (D s + u ^ 4) := by
        simp only [r]
        ring
      linarith)
  have h2 : D q + u ^ 4 ≤ (D p + u ^ 4) * Real.exp (r * (q - p)) := by
    have h3 : (D q + u ^ 4) * Real.exp (-(r * q)) ≤ (D p + u ^ 4) * Real.exp (-(r * p)) := by
      simp only [f] at h1
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (r * q)).le
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      mul_one] at h4
    rwa [show r * (q - p) = -(r * p) + r * q by ring]
  have h5 : r * (q - p) ≤ n * K := by
    calc
      r * (q - p) ≤ r * u ^ 19 := by gcongr
      _ = _ := by simp only [r]; field_simp
  have h6 : D p + u ^ 4 ≤ (C + 1) * u ^ 4 := by linarith
  calc
    D q ≤ D q + u ^ 4 := by linarith [pow_pos hu 4]
    _ ≤ (D p + u ^ 4) * Real.exp (r * (q - p)) := h2
    _ ≤ (C + 1) * u ^ 4 * Real.exp (n * K) :=
      mul_le_mul h6 (Real.exp_le_exp.mpr h5) (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- The excess stays of the order `u ^ 4` when the anisotropy increases to a small multiple
of `u ^ 19`. -/
theorem excess_plane {m m' D D' S : ℝ → ℝ} {n K C u h c : ℝ} (hn : 0 ≤ n) (hK : 0 ≤ K) (hu : 0 < u)
    (hC : 0 ≤ C) (hh : 0 < h) (hhu : h ≤ u ^ 21) (hc1 : c ≤ 1)
    (hcn : 4 * n * (2 + K * ((C + 1) * Real.exp (n * K) + 1)) * c ≤ 1)
    (hm : ∀ s, HasDerivAt m (m' s) s) (hD : ∀ s, HasDerivAt D (D' s) s)
    (hS0 : ∀ s, 0 ≤ S s) (hD' : ∀ s ∈ Icc 0 (c * u ^ 19), D' s ≤ n * S s)
    (hm' : ∀ s ∈ Icc 0 (c * u ^ 19), h * |m' s| ≤ n * √(h * m s * S s))
    (hS : ∀ s ∈ Icc 0 (c * u ^ 19), u ^ 2 ≤ 2 * m s → u ^ 23 ≤ 2 * (h * m s) →
      u ^ 19 * S s ≤ K * (u ^ 4 + D s))
    (h0 : h * m 0 = u ^ 23 ∧ D 0 ≤ C * u ^ 4 ∨
      h = u ^ 21 ∧ m 0 ≤ u ^ 2 ∧
        ∀ s ∈ Icc 0 (c * u ^ 19), m s ≤ u ^ 2 → D s ≤ C * u ^ 4) :
    ∀ s ∈ Icc 0 (c * u ^ 19), D s ≤ (C + 1) * Real.exp (n * K) * u ^ 4 := by
  have hcu : c * u ^ 19 ≤ u ^ 19 := mul_le_of_le_one_left (by positivity) hc1
  have he : 1 ≤ Real.exp (n * K) := Real.one_le_exp (by positivity)
  rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · let C₁ := (C + 1) * Real.exp (n * K)
    have hC₁ : 0 ≤ C₁ := by positivity
    let f (s : ℝ) : ℝ := h * m s
    have hf (s : ℝ) : HasDerivAt f (h * m' s) s := (hm s).const_mul h
    have hfc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
    have hlarge {s : ℝ} (hs : u ^ 23 ≤ 2 * f s) : u ^ 2 ≤ 2 * m s := by
      have h4 : 0 ≤ m s := by
        by_contra hneg
        have := mul_neg_of_pos_of_neg hh (not_le.mp hneg)
        have := pow_pos hu 23
        simp only [f] at hs
        linarith
      have h5 : u ^ 21 * u ^ 2 ≤ u ^ 21 * (2 * m s) := by
        calc
          _ = u ^ 23 := by ring
          _ ≤ 2 * (h * m s) := hs
          _ ≤ 2 * (u ^ 21 * m s) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_left h5 (by positivity)
    have hgood (s : ℝ) (hs : s ∈ Icc 0 (c * u ^ 19)) (hb : ∀ t ∈ Ioo 0 s, u ^ 23 ≤ 2 * f t) :
        D s ≤ C₁ * u ^ 4 :=
      excess_gronwall hn hK hu hC hs.1 (by linarith [hs.2]) hD
        (fun t ht => hD' t ⟨ht.1.le, ht.2.le.trans hs.2⟩)
        (fun t ht => hS t ⟨ht.1.le, ht.2.le.trans hs.2⟩ (hlarge (hb t ht)) (hb t ht)) h2
    have hclose (s : ℝ) (hs : s ∈ Icc 0 (c * u ^ 19)) : |f s - u ^ 23| < u ^ 23 / 2 := by
      by_contra hn'
      let P : Set ℝ := {t | t ∈ Icc 0 (c * u ^ 19) ∧ u ^ 23 / 2 ≤ |f t - u ^ 23|}
      have hP : IsCompact P := isCompact_Icc.inter_right
        (isClosed_le continuous_const (hfc.sub continuous_const).abs)
      obtain ⟨p, hp, hmin⟩ := hP.exists_isLeast ⟨s, hs, not_lt.mp hn'⟩
      have hb (t : ℝ) (ht : t ∈ Ico 0 p) : |f t - u ^ 23| < u ^ 23 / 2 := by
        by_contra hc'
        exact absurd (hmin ⟨⟨ht.1, ht.2.le.trans hp.1.2⟩, not_lt.mp hc'⟩) (not_le.mpr ht.2)
      have hb1 (t : ℝ) (ht : t ∈ Ico 0 p) : u ^ 23 ≤ 2 * f t := by
        linarith [(abs_lt.mp (hb t ht)).1]
      let L := n * (2 + K * (C₁ + 1)) * u ^ 4
      have hslope (t : ℝ) (ht : t ∈ Ico 0 p) : |h * m' t| ≤ L := by
        have hti : t ∈ Icc 0 (c * u ^ 19) := ⟨ht.1, ht.2.le.trans hp.1.2⟩
        have hDt := hgood t hti fun r hr => hb1 r ⟨hr.1.le, hr.2.trans ht.2⟩
        have hSt := hS t hti (hlarge (hb1 t ht)) (hb1 t ht)
        have hft : f t ≤ 2 * u ^ 23 := by
          linarith [(abs_lt.mp (hb t ht)).2, pow_pos hu 23]
        have hroot : √(f t * S t) ≤ (2 + K * (C₁ + 1)) * u ^ 4 := by
          rw [Real.sqrt_le_left (by positivity)]
          have h4 : u ^ 19 * S t ≤ K * (C₁ + 1) * u ^ 4 := by
            refine hSt.trans ?_
            rw [mul_assoc]
            gcongr
            linarith
          calc
            f t * S t ≤ 2 * u ^ 23 * S t := mul_le_mul_of_nonneg_right hft (hS0 t)
            _ = 2 * u ^ 4 * (u ^ 19 * S t) := by ring
            _ ≤ 2 * u ^ 4 * (K * (C₁ + 1) * u ^ 4) := by gcongr
            _ ≤ _ := by
              have : 0 ≤ (4 + 2 * (K * (C₁ + 1)) + (K * (C₁ + 1)) ^ 2) * u ^ 8 := by positivity
              linarith
        rw [abs_mul, abs_of_pos hh]
        calc
          _ ≤ n * √(f t * S t) := hm' t hti
          _ ≤ n * ((2 + K * (C₁ + 1)) * u ^ 4) := by gcongr
          _ = _ := by ring
      have hint : L * p ≤ u ^ 23 / 4 := by
        calc
          L * p ≤ L * (c * u ^ 19) := by gcongr; exact hp.1.2
          _ = 4 * n * (2 + K * (C₁ + 1)) * c * u ^ 23 / 4 := by simp only [L]; ring
          _ ≤ 1 * u ^ 23 / 4 := by gcongr
          _ = _ := by ring
      have hu1 := sub_le_of_deriv (f := f) (g := fun t => L * t) (g' := fun _ => L) hp.1.1
        hfc.continuousOn (continuous_const.mul continuous_id).continuousOn (fun t _ => hf t)
        (fun t _ => by simpa using (hasDerivAt_id t).const_mul L)
        fun t ht => (abs_le.mp (hslope t ⟨ht.1.le, ht.2⟩)).2
      have hu2 := sub_le_of_deriv (f := fun t => -f t) (g := fun t => L * t) (g' := fun _ => L)
        hp.1.1 hfc.neg.continuousOn (continuous_const.mul continuous_id).continuousOn
        (fun t _ => (hf t).neg) (fun t _ => by simpa using (hasDerivAt_id t).const_mul L)
        fun t ht => by linarith [(abs_le.mp (hslope t ⟨ht.1.le, ht.2⟩)).1]
      have hf0 : f 0 = u ^ 23 := h1
      have h5 : |f p - u ^ 23| ≤ u ^ 23 / 4 := by
        rw [abs_le]
        constructor <;> linarith
      have h6 := hp.2
      linarith [pow_pos hu 23]
    intro s hs
    refine hgood s hs fun t ht => ?_
    linarith [(abs_lt.mp (hclose t ⟨ht.1.le, ht.2.le.trans hs.2⟩)).1]
  · intro s hs
    have hmc : Continuous m := continuous_iff_continuousAt.mpr fun s => (hm s).continuousAt
    let P : Set ℝ := {t | t ∈ Icc 0 s ∧ m t ≤ u ^ 2}
    have hP : IsCompact P := isCompact_Icc.inter_right (isClosed_le hmc continuous_const)
    obtain ⟨p, hp, hmax⟩ := hP.exists_isGreatest ⟨0, ⟨le_rfl, hs.1⟩, h2⟩
    have hb (t : ℝ) (ht : t ∈ Ioo p s) : u ^ 2 < m t := by
      by_contra hc'
      exact absurd (hmax ⟨⟨hp.1.1.trans ht.1.le, ht.2.le⟩, not_lt.mp hc'⟩) (not_le.mpr ht.1)
    have hu2 := pow_pos hu 2
    refine excess_gronwall hn hK hu hC hp.1.2 (by linarith [hs.2, hp.1.1]) hD
      (fun t ht => hD' t ⟨hp.1.1.trans ht.1.le, ht.2.le.trans hs.2⟩)
      (fun t ht => hS t ⟨hp.1.1.trans ht.1.le, ht.2.le.trans hs.2⟩ ?_ ?_)
      (h3 p ⟨hp.1.1, hp.1.2.trans hs.2⟩ hp.2)
    · linarith [hb t ht]
    · have h4 : u ^ 21 * u ^ 2 ≤ u ^ 21 * m t := by gcongr; exact (hb t ht).le
      rw [h1]
      nlinarith [pow_pos hu 23]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure
end
