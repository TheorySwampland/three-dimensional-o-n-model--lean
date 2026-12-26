module

public import ONModel3D.StatisticalMechanics.Susceptibility.Tail.Inner

/-! Summing the third-moment costs of successive octaves up to the maximum
tested scale. The final octave may overshoot the target radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Tail

open PhaseDiagram.Decay.Radial (rad)

variable {T : Site → ℝ} {β C s D K : ℝ} {a r R : ℕ}

theorem double (B : Kernel.CutBound β T) (hK : 0 ≤ K) (ha : 0 < a)
    (hstep : ∀ t : ℕ, a ≤ t → 8 * t < R →
      inside T (16*t) ≤ inside T (8*t) + K / t) :
    inside T R ≤ inside T (8*a) + 2 * K / a := by
  have hu (n : ℕ) : ∀ t : ℕ, a ≤ t → R ≤ 8 * t * 2 ^ n →
      inside T R ≤ inside T (8*t) + 2 * K / t := by
    induction n with
    | zero =>
      intro t _ hR
      rw [pow_zero, mul_one] at hR
      exact (inside_mono B hR).trans (le_add_of_nonneg_right (by positivity))
    | succ n ih =>
      intro t ht hR
      by_cases h : R ≤ 8*t
      · exact (inside_mono B h).trans (le_add_of_nonneg_right (by positivity))
      have h2 : R ≤ 8 * (2*t) * 2 ^ n := hR.trans_eq (by ring)
      have h3 := ih (2*t) (by omega) h2
      rw [show 8*(2*t) = 16*t by ring, Nat.cast_mul, Nat.cast_ofNat] at h3
      refine h3.trans ((add_le_add (hstep t ht (lt_of_not_ge h)) le_rfl).trans_eq ?_)
      ring
  exact hu R a le_rfl ((show R < 2 ^ R from Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_left _ (by omega)))

theorem near (B : Kernel.CutBound β T) (hs : 0 < s) (hm : (∑' x, T x) = s)
    (hC : 0 ≤ C) (hD : 1 ≤ D) (hR : (R : ℝ) ≤ 8 * s)
    (ho : ∀ a : ℕ, 4 * D ≤ (a : ℝ) → (a : ℝ) ≤ s →
      band T a ≤ 3 * (C * s * (D / a) ^ 4)) :
    inside T R ≤ (64000 + 24576 * C) * s * D ^ 3 := by
  have hd := zero_lt_one.trans_le hD
  let a := ⌈4 * D⌉₊
  have ha : 4 * D ≤ (a : ℝ) := Nat.le_ceil _
  have ha' : (a : ℝ) ≤ 5 * D := by
    have he : (a : ℝ) < 4 * D + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [he, hD]
  have ha0 : 0 < a := Nat.cast_pos.mp (show (0 : ℝ) < a by linarith only [ha, hd])
  let K := 12288 * C * s * D ^ 4
  have hK : 0 ≤ K := by unfold K; positivity
  have hu : inside T R ≤ inside T (8*a) + 2 * K / a := by
    refine double B hK ha0 (fun t ht h' => increment_le B (by omega) (ho t ?_ ?_))
    · exact ha.trans (Nat.cast_le.mpr ht)
    · have h'' : 8 * (t : ℝ) < R := by exact_mod_cast h'
      linarith only [hR, h'']
  have h1 : inside T (8*a) ≤ (40 * D) ^ 3 * s := by
    refine (inside_le B hm _).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) ?_ _) hs.le)
    push_cast
    linarith only [ha']
  have h2 := div_le_div_of_nonneg_left (mul_nonneg zero_le_two hK) hd
    (show D ≤ (a : ℝ) by linarith only [hd, ha])
  refine hu.trans ((add_le_add h1 h2).trans_eq ?_)
  unfold K
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Tail
end
