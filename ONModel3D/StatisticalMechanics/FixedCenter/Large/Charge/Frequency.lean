module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Stiffness
import Mathlib.Tactic.ComputeDegree

/-! Tables which change sign under a transverse translation only contain
frequencies above the corner frequency, so their curvature is at least the
stiffness, continuity/smooth-charge.md, lines 141–165. The frequency at the
end of the band is included. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open Polynomial Spectrum

section Cosine

variable {m : ℕ} {c : ℕ → ℝ}

theorem difference_end {m l : ℕ} (hl : l < m) :
    wavePoly m (l+1) - wavePoly m (m+1) =
      C (2 * (Real.cos (freq m (l+1)) - Real.cos (freq m (m+1)))) *
        (X * ((1 - X)^2 * ∏ j ∈ (Finset.range m).erase l, quad m (j+1))) := by
  apply mul_right_cancel₀ (mul_ne_zero (quad_ne_zero m (m+1)) (quad_ne_zero m (l+1)))
  rw [difference, ← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hl), quad_half]
  ring

/-- The cosine sums decrease up to the end of the band. -/
theorem cosine_antitone (h : Hankel m c) (hc : ∀ x ≤ len m, c (len m - x) = c x) {l k : ℕ}
    (hl : l ≤ k) (hk : k ≤ m+1) : cosineSum m c k ≤ cosineSum m c l := by
  rcases hk.eq_or_lt with rfl | hlt
  · rcases Nat.eq_zero_or_pos l with rfl | hp
    · exact h.cosine_le_zero hc le_rfl
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      rcases (Nat.succ_le_succ_iff.mp hl).eq_or_lt with rfl | hlm
      · exact le_rfl
      · have hcos := cos_freq_antitone hl le_rfl
        have hn : 0 ≤ moment c (wavePoly m (l+1) - wavePoly m (m+1)) := by
          rw [difference_end hlm, ← smul_eq_C_mul, map_smul, smul_eq_mul]
          refine mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hcos)) ?_
          have hb : TwoSquare 1 ((1-X)^2 : ℝ[X]) :=
            ⟨1-X, 0, by compute_degree, by simp, by ring⟩
          refine (hb.prod _).nonneg ?_ h
          rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hlm), Finset.card_range]
          omega
        rw [map_sub, moment_wavePoly hc, moment_wavePoly hc] at hn
        linarith only [hn]
  · exact h.cosine_le hc hl (Nat.lt_succ_iff.mp hlt)

theorem transform_antitone {F : ZMod (len m) → ℝ} (h : Hankel m (fun x => F x))
    (he : ∀ x, F (-x) = F x) {l k : ZMod (len m)} (hl : height l ≤ height k) :
    ∑ x, F x * cosine k x ≤ ∑ x, F x * cosine l x := by
  rw [sum_cosine, sum_cosine]
  exact cosine_antitone h (even_cast he) hl (height_le k)

end Cosine

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

theorem symbol_antitone {n m : ℕ} [NeZero n] (hβ : 0 ≤ β) {κ k l : ZMod (len m)}
    (hk : height κ ≤ height k) (hl : height κ ≤ height l) :
    symbol β i j n (len m) 0 k l ≤ symbol β i j n (len m) 0 κ κ := by
  have h {a b : ZMod (len m)} (c : ZMod (len m)) (hab : height a ≤ height b) :
      symbol β i j n (len m) 0 b c ≤ symbol β i j n (len m) 0 a c := by
    rw [symbol_eq_strip, symbol_eq_strip]
    exact transform_antitone (strip_hankel hβ c) (fun x => strip_neg c x) hab
  calc
    _ ≤ symbol β i j n (len m) 0 κ l := h l hk
    _ = symbol β i j n (len m) 0 l κ := symbol_swap _ _
    _ ≤ _ := h κ hl

section Support

variable {n M : ℕ} [NeZero n] [NeZero M]

theorem character_eq_neg_one {α : Prism n M → ℝ} {h : Prism n M} (hα : ∀ x, α (x+h) = -α x)
    {k : Prism n M} (hk : power α k ≠ 0) : character k h = -1 := by
  have h1 := power_difference α h k
  have h2 : (fun x => α (x+h) - α x) = fun x => (-2 : ℝ) * α x := by
    funext x
    rw [hα]
    ring
  have h3 : power (fun x => (-2 : ℝ) * α x) k = 4 * power α k := by
    have ht : transform (fun x => (-2 : ℝ) * α x) k = ((-2 : ℝ) : ℂ) * transform α k := by
      unfold transform
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast
      ring
    rw [power, ht, Complex.normSq_mul, Complex.normSq_ofReal, power]
    norm_num
  rw [h2, h3] at h1
  have h4 : Complex.normSq (character k h - 1) = 4 := (mul_right_cancel₀ hk h1).symm
  have h5 := character_mul_conj k h
  rw [Complex.mul_conj] at h5
  have h6 : Complex.normSq (character k h) = 1 := by exact_mod_cast h5
  rw [Complex.normSq_apply] at h4 h6
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at h4
  have h7 : (character k h).re = -1 := by nlinarith only [h4, h6]
  have h8 : (character k h).im = 0 := by
    rw [h7] at h6
    nlinarith only [h6, sq_nonneg (character k h).im]
  exact Complex.ext (by rw [h7]; simp) (by rw [h8]; simp)

theorem character_eq_one {α : Prism n M → ℝ} {h : Prism n M} (hα : ∀ x, α (x+h) = α x)
    {k : Prism n M} (hk : power α k ≠ 0) : character k h = 1 := by
  have h1 := power_difference α h k
  have h2 : (fun x => α (x+h) - α x) = fun _ => (0:ℝ) := by
    funext x
    rw [hα, sub_self]
  have h3 : power (fun _ : Prism n M => (0:ℝ)) k = 0 := by simp [power, transform]
  rw [h2, h3] at h1
  have h4 := (mul_eq_zero.mp h1.symm).resolve_right hk
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp h4)

end Support

/-- A frequency whose character at half a period of the wave is minus one lies
above the frequency of the wave. -/
theorem height_ge {m q s : ℕ} (hs : 2 * q * s = len m) {k : ZMod (len m)}
    (hk : wind k ((q : ℕ) : ZMod (len m)) = -1) : s ≤ height k := by
  have hs0 : 0 < s := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hs
    exact (len_pos m).ne hs
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero, zero_mul] at hs
    exact (len_pos m).ne hs
  have h1 : wind k ((q : ℕ) : ZMod (len m)) = Complex.exp (2 * Real.pi * Complex.I *
      ((k.val * q : ℕ) : ℂ) / len m) := by
    have he : k * ((q : ℕ) : ZMod (len m)) = ((k.val * q : ℕ) : ZMod (len m)) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [wind, he, ← Int.cast_natCast (k.val * q), ZMod.stdAddChar_coe]
    push_cast
    rfl
  rw [h1, ← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int] at hk
  obtain ⟨a, ha⟩ := hk
  have hl : (len m : ℂ) = 2 * q * s := by exact_mod_cast hs.symm
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0.ne'
  have hs' : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs0.ne'
  have h2 : (k.val : ℂ) = s * (1 + 2 * a) := by
    rw [hl] at ha
    push_cast at ha
    field_simp at ha
    linear_combination ha
  have h3 : (k.val : ℤ) = s * (1 + 2 * a) := by exact_mod_cast h2
  have hv := ZMod.val_lt k
  have ha0 : 0 ≤ a := by
    by_contra hn
    have : 1 + 2 * a ≤ -1 := by omega
    have h4 : (s:ℤ) * (1 + 2*a) ≤ s * -1 := mul_le_mul_of_nonneg_left this (by omega)
    omega
  have h5 : a + 1 ≤ q := by
    by_contra hn
    have h6 : (q : ℤ) ≤ a := by omega
    have h7 : (s:ℤ) * (1 + 2*q) ≤ s * (1 + 2*a) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h8 : ((2 * q * s : ℕ) : ℤ) = len m := by exact_mod_cast hs
    push_cast at h8
    nlinarith only [h3, h7, h8, hv, (Int.ofNat_lt.mpr hv), (Int.ofNat_lt.mpr hs0)]
  have h9 : (s:ℤ) ≤ k.val := by
    rw [h3]
    nlinarith only [ha0, (Int.ofNat_lt.mpr hs0)]
  have h10 : (k.val : ℤ) + s ≤ len m := by
    have h8 : ((2 * q * s : ℕ) : ℤ) = len m := by exact_mod_cast hs
    push_cast at h8
    rw [h3, ← h8]
    nlinarith only [h5, (Int.ofNat_lt.mpr hs0)]
  unfold height
  omega

/-- The curvature of a table which only depends on the section and changes
sign under both transverse translations. -/
theorem antiperiodic_curvature {n M q : ℕ} [NeZero n] [NeZero M] (hβ : 0 ≤ β)
    (hq : 2 ≤ q) (hM : 2 * q ∣ M) (g : ZMod M × ZMod M → ℝ)
    (h1 : ∀ x, g (x + ((q : ZMod M), 0)) = -g x) (h2 : ∀ x, g (x + (0, (q : ZMod M))) = -g x) :
    stiffness β i j n M q * (n * ∑ x, g x^2) ≤
      torusCurvature β (prismMap n M) i j (timeTable fun x : Prism n M => g x.2) := by
  obtain ⟨s, rfl⟩ := hM
  have hs0 : s ≠ 0 := fun h => NeZero.ne (2*q*s) (by rw [h, mul_zero])
  have hqs : q * s ≠ 0 := Nat.mul_ne_zero (by omega) hs0
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hqs
  have hl : 2 * q * s = len m := by rw [mul_assoc, hm]; rfl
  have h2s : 2 * s ≤ m + 1 := (Nat.mul_le_mul_right s hq).trans_eq hm
  have hsl : s < 2 * q * s := by
    rw [mul_assoc, hm]
    omega
  have hw := wave_eq (n := n) (by omega : 0 < q) rfl hsl
  rw [stiffness, hw]
  generalize hMM : 2 * q * s = M at *
  subst hl
  have hv : ((s : ℕ) : ZMod (len m)).val = s := ZMod.val_cast_of_lt hsl
  have hk : height ((s : ℕ) : ZMod (len m)) = s := by
    rw [height, hv]
    unfold len
    omega
  have hκ : 2 * ((s : ℕ) : ZMod (len m)) ≠ 0 := by
    have h3 : 2 * ((s : ℕ) : ZMod (len m)) = ((2*s : ℕ) : ZMod (len m)) := by push_cast; rfl
    rw [h3]
    intro h0
    have h4 := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have h5 := Nat.le_of_dvd (by omega) h4
    unfold len at h5
    omega
  let α : Prism n (len m) → ℝ := fun x => g x.2
  let κ := ((s : ℕ) : ZMod (len m))
  have hc : (0:ℝ) < (n * (len m)^2 : ℕ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos n) (pow_pos (len_pos m) 2))
  have hsum : ∑ x, α x^2 = n * ∑ x, g x^2 := by
    rw [Fintype.sum_prod_type]
    simp only [α, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hp (k : Prism n (len m)) (h0 : power α k ≠ 0) :
      symbol β i j n (len m) k.1 k.2.1 k.2.2 ≤ symbol β i j n (len m) 0 κ κ := by
    have e1 := character_eq_one (h := (1, 0, 0)) (fun x => congrArg g (add_zero x.2)) h0
    have e2 := character_eq_neg_one (h := (0, ((q : ZMod (len m)), 0))) (fun x => h1 x.2) h0
    have e3 := character_eq_neg_one (h := (0, (0, (q : ZMod (len m))))) (fun x => h2 x.2) h0
    simp only [character, wind_comm _ 0, wind_zero, mul_one, one_mul] at e1 e2 e3
    have hk1 : k.1 = 0 := by
      rw [wind, mul_one] at e1
      have := (ZMod.injective_stdAddChar (N := n)) (e1.trans (AddChar.map_zero_eq_one _).symm)
      exact this
    rw [hk1]
    exact symbol_antitone hβ (hk.trans_le (height_ge hMM e2)) (hk.trans_le (height_ge hMM e3))
  have hs := sum_symbol_power (ψ := corr β (prismMap n (len m)) i j) (fun x => corr_time x.1 x.2)
    (fun x => corr_side x.1 x.2.1 x.2.2) (fun x => corr_last x) α
  have hle : ∑ k, cosineSymbol (corr β (prismMap n (len m)) i j) k * power α k ≤
      symbol β i j n (len m) 0 κ κ * ∑ k, power α k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases h0 : power α k = 0
    · rw [h0, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hp k h0) (power_nonneg α k)
  rw [hs, sum_power, mul_left_comm] at hle
  have hle' := le_of_mul_le_mul_left hle hc
  have hcast : ((n * (len m)^2 : ℕ) : ℝ) = (n : ℝ) * (len m : ℝ)^2 := by push_cast; rfl
  rw [curvature_corner hκ, hcast, mul_div_cancel_left₀ _ (by rw [← hcast]; exact hc.ne'), ← hsum]
  change _ ≤ torusCurvature β (prismMap n (len m)) i j (timeTable α)
  rw [curvature_time]
  nlinarith only [mul_le_mul_of_nonneg_left hle' (sq_nonneg β)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
