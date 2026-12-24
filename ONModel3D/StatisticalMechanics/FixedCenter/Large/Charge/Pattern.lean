module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Split
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Torus
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp

/-! The profile of the real rotation on a periodic section. It vanishes on
the white cells of a chess board of side `q` and rises to a half turn inside
the black cells, over a boundary layer of width `d`,
continuity/smooth-charge.md, lines 83–123. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

/-- The rise from the two ends of a cell, cut off at one. -/
def ramp (q d p : ℕ) : ℝ := min 1 ((min p (q - 1 - p) : ℕ) / d)

variable {q d : ℕ}

theorem ramp_nonneg (q d p : ℕ) : 0 ≤ ramp q d p := le_min zero_le_one (by positivity)

theorem ramp_le_one (q d p : ℕ) : ramp q d p ≤ 1 := min_le_left _ _

theorem ramp_zero (q d : ℕ) : ramp q d 0 = 0 := by
  rw [ramp, Nat.zero_min, Nat.cast_zero, zero_div]
  exact min_eq_right zero_le_one

theorem ramp_last (q d : ℕ) : ramp q d (q - 1) = 0 := by
  rw [ramp, Nat.sub_self, Nat.min_zero, Nat.cast_zero, zero_div]
  exact min_eq_right zero_le_one

theorem ramp_eq_one (hd : 0 < d) {p : ℕ} (h1 : d ≤ p) (h2 : d ≤ q - 1 - p) : ramp q d p = 1 := by
  refine min_eq_left ((one_le_div (Nat.cast_pos.mpr hd)).mpr ?_)
  exact_mod_cast le_min h1 h2

/-- The step to the next position in a cell. -/
def rampStep (q d p : ℕ) : ℝ := ramp q d ((p + 1) % q) - ramp q d p

theorem sq_rampStep_le (hd : 0 < d) {p : ℕ} (hp : p < q) :
    rampStep q d p^2 ≤ (if p < d then 1 / (d:ℝ)^2 else 0) +
      if q - 1 - p < d + 1 then 1 / (d:ℝ)^2 else 0 := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hn : 0 ≤ (if p < d then 1 / (d:ℝ)^2 else 0) := by split_ifs <;> positivity
  have hn' : 0 ≤ (if q - 1 - p < d + 1 then 1 / (d:ℝ)^2 else 0) := by split_ifs <;> positivity
  by_cases hl : p + 1 = q
  · have he : rampStep q d p = 0 := by
      rw [rampStep, hl, Nat.mod_self, ramp_zero, show p = q - 1 by omega, ramp_last, sub_zero]
    rw [he, zero_pow two_ne_zero]
    exact add_nonneg hn hn'
  · have hm : (p + 1) % q = p + 1 := Nat.mod_eq_of_lt (by omega)
    by_cases hc : d ≤ p ∧ d + 1 ≤ q - 1 - p
    · have he : rampStep q d p = 0 := by
        rw [rampStep, hm, ramp_eq_one hd (by omega) (by omega), ramp_eq_one hd hc.1 (by omega),
          sub_self]
      rw [he, zero_pow two_ne_zero]
      exact add_nonneg hn hn'
    · have hs : |rampStep q d p| ≤ 1 / d := by
        rw [rampStep, hm, ramp, ramp]
        refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
        rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← sub_div, abs_div, abs_of_pos hd']
        refine div_le_div_of_nonneg_right ?_ hd'.le
        have h1 : min (p+1) (q - 1 - (p+1)) ≤ min p (q - 1 - p) + 1 := by omega
        have h2 : min p (q - 1 - p) ≤ min (p+1) (q - 1 - (p+1)) + 1 := by omega
        rw [abs_le]
        constructor
        · have : ((min p (q - 1 - p) : ℕ) : ℝ) ≤ ((min (p+1) (q - 1 - (p+1)) : ℕ) : ℝ) + 1 := by
            exact_mod_cast h2
          linarith only [this]
        · have : ((min (p+1) (q - 1 - (p+1)) : ℕ) : ℝ) ≤ ((min p (q - 1 - p) : ℕ) : ℝ) + 1 := by
            exact_mod_cast h1
          linarith only [this]
      have hsq : rampStep q d p^2 ≤ 1 / (d:ℝ)^2 := by
        rw [← sq_abs]
        refine (pow_le_pow_left₀ (abs_nonneg _) hs 2).trans_eq ?_
        rw [div_pow, one_pow]
      by_cases h1 : p < d
      · rw [ite_eq_left h1]
        exact hsq.trans (le_add_of_nonneg_right hn')
      · have h2 : q - 1 - p < d + 1 := by
          by_contra h3
          exact hc ⟨by omega, by omega⟩
        rw [ite_eq_left h2]
        exact hsq.trans (le_add_of_nonneg_left hn)

theorem sum_rampStep_le (hd : 0 < d) (q : ℕ) :
    ∑ p ∈ Finset.range q, rampStep q d p^2 ≤ 3 / d := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  refine (Finset.sum_le_sum fun p hp => sq_rampStep_le hd (Finset.mem_range.mp hp)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h1 : ((Finset.range q).filter fun p => p < d).card ≤ d := by
    refine (Finset.card_le_card (t := Finset.range d) fun p hp => ?_).trans_eq (Finset.card_range d)
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  have h2 : ((Finset.range q).filter fun p => q - 1 - p < d + 1).card ≤ d + 1 := by
    have hi : ((Finset.range q).filter fun p => q - 1 - p < d + 1).card ≤
        (Finset.range (d+1)).card := by
      refine Finset.card_le_card_of_injOn (fun p => q - 1 - p)
        (fun p hp => Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)) ?_
      intro a ha b hb hab
      have h3 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have h4 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      dsimp only at hab
      omega
    rwa [Finset.card_range] at hi
  have h3 : (((Finset.range q).filter fun p => p < d).card : ℝ) ≤ d := by exact_mod_cast h1
  have h4 : (((Finset.range q).filter fun p => q - 1 - p < d + 1).card : ℝ) ≤ d + 1 := by
    exact_mod_cast h2
  have h5 : (1:ℝ) ≤ d := by exact_mod_cast hd
  rw [← add_mul, mul_one_div, div_le_div_iff₀ (by positivity) hd']
  nlinarith only [h3, h4, h5]

theorem sum_periodic (f : ℕ → ℝ) (q s : ℕ) :
    ∑ k ∈ Finset.range (q * s), f (k % q) = s * ∑ p ∈ Finset.range q, f p := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have h : ∑ k ∈ Finset.range q, f ((q * s + k) % q) = ∑ p ∈ Finset.range q, f p :=
      Finset.sum_congr rfl fun k hk => by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
    rw [h]
    push_cast
    ring

theorem sum_val {M : ℕ} [NeZero M] (f : ℕ → ℝ) :
    ∑ x : ZMod M, f x.val = ∑ k ∈ Finset.range M, f k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  exact Fin.sum_univ_eq_sum_range f (m+1)

section Residue

variable {M : ℕ} [NeZero M]

theorem val_add_mod {r : ℕ} (hr : r ∣ M) (x : ZMod M) (a : ℕ) :
    (x + (a : ZMod M)).val % r = (x.val + a) % r := by
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hr, ZMod.val_natCast, Nat.add_mod,
    Nat.mod_mod_of_dvd _ hr, ← Nat.add_mod]

/-- The position in a cell and the colour of a cell along one direction. -/
def colour (q : ℕ) (x : ZMod M) : ℕ := x.val % (2 * q) / q

theorem position_shift (hM : 2 * q ∣ M) (x : ZMod M) : (x + (q : ZMod M)).val % q = x.val % q := by
  rw [val_add_mod ((Nat.dvd_mul_left q 2).trans hM), Nat.add_mod_right]

omit [NeZero M] in
theorem colour_lt (hq : 0 < q) (x : ZMod M) : colour q x < 2 := by
  rw [colour, Nat.div_lt_iff_lt_mul hq]
  exact Nat.mod_lt _ (by omega)

theorem colour_shift (hq : 0 < q) (hM : 2 * q ∣ M) (x : ZMod M) :
    colour q (x + (q : ZMod M)) = 1 - colour q x := by
  rw [colour, colour, val_add_mod hM, ← Nat.mod_add_mod]
  have h : x.val % (2 * q) < 2 * q := Nat.mod_lt _ (by omega)
  generalize x.val % (2 * q) = r at h ⊢
  rcases lt_or_ge r q with h1 | h1
  · rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt h1, Nat.add_div_right _ hq,
      Nat.div_eq_of_lt h1]
  · have h2 : (r + q) % (2 * q) = r - q := by
      rw [show r + q = (r - q) + 2 * q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h3 : r / q = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [h2, h3, Nat.div_eq_of_lt (by omega)]

theorem position_next (hM : 2 * q ∣ M) (x : ZMod M) :
    (x + 1).val % q = (x.val % q + 1) % q := by
  have h := val_add_mod ((Nat.dvd_mul_left q 2).trans hM) x 1
  rw [Nat.cast_one] at h
  rw [h, Nat.mod_add_mod]

/-- The colour only changes at the end of a cell. -/
theorem colour_next (hq : 0 < q) (hM : 2 * q ∣ M) (x : ZMod M) (h : x.val % q + 1 ≠ q) :
    colour q (x + 1) = colour q x := by
  have h1 := val_add_mod hM x 1
  rw [Nat.cast_one] at h1
  rw [colour, colour, h1, ← Nat.mod_add_mod]
  have h2 : x.val % (2 * q) < 2 * q := Nat.mod_lt _ (by omega)
  have h3 : x.val % (2 * q) % q = x.val % q := Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left q 2)
  rw [← h3] at h
  generalize x.val % (2 * q) = r at h h2 ⊢
  have h4 : r % q + 1 < q := by
    have := Nat.mod_lt r hq
    omega
  have h5 := Nat.div_add_mod r q
  have h6 : (r + 1) / q = r / q := by
    refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [mul_comm]
      omega
    · rw [Nat.succ_mul, mul_comm]
      omega
  have h7 : r + 1 < 2 * q := by
    have h8 : r / q ≤ 1 := by
      have := (Nat.div_lt_iff_lt_mul hq).mpr h2
      omega
    have h9 : q * (r / q) ≤ q * 1 := Nat.mul_le_mul_left q h8
    omega
  rw [Nat.mod_eq_of_lt h7, h6]

/-- The largest angle at a position. -/
def crest (q d : ℕ) (x : ZMod M × ZMod M) : ℝ :=
  Real.pi * (ramp q d (x.1.val % q) * ramp q d (x.2.val % q))

/-- The angle of the real rotation. -/
def profile (q d : ℕ) (x : ZMod M × ZMod M) : ℝ :=
  if colour q x.1 = colour q x.2 then 0 else crest q d x

theorem crest_shift (hM : 2 * q ∣ M) (x : ZMod M × ZMod M) :
    crest q d (x + ((q : ZMod M), 0)) = crest q d x ∧
      crest q d (x + (0, (q : ZMod M))) = crest q d x := by
  constructor
  · change Real.pi * (ramp q d ((x.1 + (q : ZMod M)).val % q) * ramp q d ((x.2 + 0).val % q)) = _
    rw [position_shift hM, add_zero]
    rfl
  · change Real.pi * (ramp q d ((x.1 + 0).val % q) * ramp q d ((x.2 + (q : ZMod M)).val % q)) = _
    rw [position_shift hM, add_zero]
    rfl

theorem profile_shift (hq : 0 < q) (hM : 2 * q ∣ M) (x : ZMod M × ZMod M) :
    profile q d (x + ((q : ZMod M), 0)) = crest q d x - profile q d x ∧
      profile q d (x + (0, (q : ZMod M))) = crest q d x - profile q d x := by
  have h1 := colour_lt hq x.1
  have h2 := colour_lt hq x.2
  have e1 : colour q (x + ((q : ZMod M), 0)).1 = 1 - colour q x.1 := colour_shift hq hM x.1
  have e2 : colour q (x + ((q : ZMod M), 0)).2 = colour q x.2 := by
    change colour q (x.2 + 0) = _
    rw [add_zero]
  have e3 : colour q (x + (0, (q : ZMod M))).1 = colour q x.1 := by
    change colour q (x.1 + 0) = _
    rw [add_zero]
  have e4 : colour q (x + (0, (q : ZMod M))).2 = 1 - colour q x.2 := colour_shift hq hM x.2
  unfold profile
  rw [e1, e2, e3, e4, (crest_shift hM x).1, (crest_shift hM x).2]
  by_cases h : colour q x.1 = colour q x.2
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right h, ite_eq_left (by omega), ite_eq_left (by omega), sub_self]
    exact ⟨rfl, rfl⟩

theorem abs_profile_step (hq : 0 < q) (hM : 2 * q ∣ M) (x : ZMod M × ZMod M) :
    |profile q d (x.1 + 1, x.2) - profile q d x| ≤ Real.pi * |rampStep q d (x.1.val % q)| ∧
      |profile q d (x.1, x.2 + 1) - profile q d x| ≤ Real.pi * |rampStep q d (x.2.val % q)| := by
  have hlast (y : ZMod M) (h : y.val % q + 1 = q) : ramp q d (y.val % q) = 0 ∧
      ramp q d ((y + 1).val % q) = 0 := by
    refine ⟨?_, ?_⟩
    · rw [show y.val % q = q - 1 by omega, ramp_last]
    · rw [position_next hM, h, Nat.mod_self, ramp_zero]
  have hb (a b c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) : |Real.pi * (a * c) - Real.pi * (b * c)| ≤
      Real.pi * |a - b| := by
    rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) hc1) Real.pi_pos.le
  constructor
  · by_cases h : x.1.val % q + 1 = q
    · obtain ⟨h1, h2⟩ := hlast x.1 h
      have e1 : crest q d x = 0 := by rw [crest, h1, zero_mul, mul_zero]
      have e2 : crest q d (x.1 + 1, x.2) = 0 := by
        change Real.pi * (ramp q d ((x.1 + 1).val % q) * _) = 0
        rw [h2, zero_mul, mul_zero]
      unfold profile
      rw [e1, e2, ite_self, ite_self, sub_self, abs_zero]
      positivity
    · unfold profile
      rw [colour_next hq hM x.1 h]
      split_ifs
      · rw [sub_self, abs_zero]
        positivity
      · change |Real.pi * (ramp q d ((x.1 + 1).val % q) * ramp q d (x.2.val % q)) - _| ≤ _
        rw [position_next hM]
        exact hb _ _ _ (ramp_nonneg _ _ _) (ramp_le_one _ _ _)
  · by_cases h : x.2.val % q + 1 = q
    · obtain ⟨h1, h2⟩ := hlast x.2 h
      have e1 : crest q d x = 0 := by rw [crest, h1, mul_zero, mul_zero]
      have e2 : crest q d (x.1, x.2 + 1) = 0 := by
        change Real.pi * (_ * ramp q d ((x.2 + 1).val % q)) = 0
        rw [h2, mul_zero, mul_zero]
      unfold profile
      rw [e1, e2, ite_self, ite_self, sub_self, abs_zero]
      positivity
    · unfold profile
      rw [colour_next hq hM x.2 h]
      split_ifs
      · rw [sub_self, abs_zero]
        positivity
      · change |Real.pi * (ramp q d (x.1.val % q) * ramp q d ((x.2 + 1).val % q)) - _| ≤ _
        rw [position_next hM, crest, mul_comm (ramp q d (x.1.val % q)),
          mul_comm (ramp q d (x.1.val % q))]
        exact hb _ _ _ (ramp_nonneg _ _ _) (ramp_le_one _ _ _)

/-- The gradient energy of the profile in a section. -/
theorem sum_profile_le (hq : 0 < q) (hd : 0 < d) (hM : 2 * q ∣ M) :
    ∑ e : (ZMod M × ZMod M) × Fin 2,
      (profile q d (sectionTarget M e) - profile q d e.1)^2 ≤
        6 * Real.pi^2 * M^2 / (q * d) := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : ∑ x : ZMod M, rampStep q d (x.val % q)^2 ≤ M / q * (3 / d) := by
    obtain ⟨s, hs⟩ := (Nat.dvd_mul_left q 2).trans hM
    rw [sum_val fun k => rampStep q d (k % q)^2, hs, sum_periodic (fun p => rampStep q d p^2)]
    push_cast
    rw [mul_div_cancel_left₀ _ hq'.ne']
    exact mul_le_mul_of_nonneg_left (sum_rampStep_le hd q) (Nat.cast_nonneg _)
  have hsq {a b : ℝ} (h : |a| ≤ Real.pi * |b|) : a^2 ≤ Real.pi^2 * b^2 := by
    rw [← sq_abs a, ← sq_abs b, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ x : ZMod M × ZMod M, (Real.pi^2 * rampStep q d (x.1.val % q)^2 +
        Real.pi^2 * rampStep q d (x.2.val % q)^2) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Fin.sum_univ_two]
      exact add_le_add (hsq (abs_profile_step hq hM x).1) (hsq (abs_profile_step hq hM x).2)
    _ = 2 * (Real.pi^2 * (M * ∑ x : ZMod M, rampStep q d (x.val % q)^2)) := by
      rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    _ ≤ 2 * (Real.pi^2 * (M * (M / q * (3 / d)))) := by gcongr
    _ = _ := by
      field_simp
      ring

end Residue

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
