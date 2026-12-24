module

public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Family
import Mathlib.Tactic.Linarith

/-! The short part of the velocity does not contribute to the pairing with the
quadrant derivatives, continuity/stiffness.md, after (5). It is of the order R⁻² at
every site and decays away from the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open Filter MeasureTheory
open Color (shade)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact (sample)
open Mark (Axes)
open Strip (balancedShort HasBalance)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : ℕ → SpinConfiguration N → ℝ} {ℓ : RealTest → ℝ} {K : Site → SpinConfiguration N → ℝ}
  {w : ℝ → ℕ → Finset Site → ℝ} {C : ℝ} {D V : ℝ → ℕ → Site → SpinConfiguration N → ℝ}
  {n L : ℕ} {c d₀ : ℝ} {g : RealTest}

/-- The number of steps between a site and a box, without the last one. -/
def lag (L R : ℕ) (x : Site) : ℕ := ⌊dist x 0 - L * R⌋₊

theorem lag_le (L R : ℕ) (x : Site) : ∀ y ∈ box (L * R), (lag L R x : ℝ) ≤ dist x y := by
  intro y hy
  have h1 : dist y 0 ≤ L * R := (dist_pi_le_iff (by positivity)).mpr fun i => by
    rw [Int.dist_eq, Pi.zero_apply, Int.cast_zero, sub_zero]
    exact_mod_cast Cut.mem_box.mp hy i
  rcases le_total 0 (dist x 0 - L * R) with h2 | h2
  · refine (Nat.floor_le h2).trans ?_
    linarith [dist_triangle x y 0]
  · rw [lag, Nat.floor_of_nonpos h2, Nat.cast_zero]
    exact dist_nonneg

theorem weight_le_lag (L R : ℕ) (x : Site) :
    Twist.weight x ≤ (2 + (lag L R x : ℝ)) * (1 + L * R) := by
  have h1 : dist x 0 - L * R < lag L R x + 1 := Nat.lt_floor_add_one _
  have h2 : Twist.weight x = 1 + dist x 0 := by rw [Twist.weight, dist_zero_right]
  have h3 : (0:ℝ) ≤ lag L R x := Nat.cast_nonneg _
  have h4 : (0:ℝ) ≤ L * R := by positivity
  rw [h2]
  nlinarith

/-- The pairing of the short part over all finite sets of sites. -/
theorem Cuts.short_le (hc : Cuts β E ν F ℓ K w C D V) (ht : IsTranslationInvariant ν)
    (hb : HasBalance β E ν n c d₀ L) (hm : ∀ R x, Measurable (balancedShort β E n c d₀ L R (sample R g) x))
    (hg : ∀ x, |g x| ≤ 1) {ε : ℝ} (hε : ε ∈ Set.Ioo (0:ℝ) (1/4)) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ R : ℕ in atTop, ∀ Z : Finset Site,
      (∀ x ∈ Z, Integrable (fun η => balancedShort β E n c d₀ L R (sample R g) x η * D ε R x η)
        (shade E ν).toMeasure) ∧
      ∑ x ∈ Z, ∫ η, |balancedShort β E n c d₀ L R (sample R g) x η * D ε R x η| ∂(shade E ν).toMeasure ≤
        θ * (R:ℝ) ^ (1/2 : ℝ) := by
  obtain ⟨C₁, b, hb0, hshort⟩ := hb.short 4 (by norm_num)
  obtain ⟨C₂, hC₂⟩ := Cut.Sign.exists_pow_mul_exp_le (half_pos hb0) 4
  have hC₂0 : 0 ≤ C₂ := le_trans (by positivity) (hC₂ 0 le_rfl)
  let κ := ∫ η, K 0 η ^ 4 ∂(shade E ν).toMeasure
  let A := √κ * (√(max C₁ 0) * C₂) * (1 + L) ^ 4 * Cut.totalWeight
  have hA : 0 ≤ A := by
    have := Cut.totalWeight_nonneg
    positivity
  have hlim : Tendsto (fun R : ℕ => √(C / ε * (A / (R:ℝ) ^ 3))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun R : ℕ => A / (R:ℝ) ^ 3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop three_ne_zero).comp tendsto_natCast_atTop_atTop)
    have h3 : Tendsto (fun R : ℕ => C / ε * (A / (R:ℝ) ^ 3)) atTop (𝓝 0) := by
      simpa using h2.const_mul (C / ε)
    have h4 := (Real.continuous_sqrt.tendsto 0).comp h3
    rw [Real.sqrt_zero] at h4
    exact h4
  filter_upwards [hlim.eventually (ge_mem_nhds hθ), eventually_ge_atTop 1,
    isFlux_of_budget hc.weight hc.nonneg hε.1 (hc.budget ε hε)] with R h1 hR h2 Z
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  let u (x : Site) := balancedShort β E n c d₀ L R (sample R g) x
  have hu (x : Site) : MemLp (u x) 4 (shade E ν).toMeasure ∧
      √(∫ η, u x η ^ 4 ∂(shade E ν).toMeasure) ≤
        ((R:ℝ) ^ 4)⁻¹ * (√(max C₁ 0) * Real.exp (-(b / 2 * (lag L R x : ℝ) ^ (1/4 : ℝ)))) := by
    obtain ⟨i1, h3⟩ := hshort R hR (sample R g) (fun x => hg _) x (lag L R x) (lag_le L R x)
    have e (η : SpinConfiguration N) : |(R:ℝ) ^ 2 * u x η| ^ 4 = (R:ℝ) ^ 8 * u x η ^ 4 := by
      rw [(by decide : Even 4).pow_abs]
      ring
    simp only [u] at e
    simp only [e] at i1 h3
    have i2 : Integrable (fun η => u x η ^ 4) (shade E ν).toMeasure := by
      refine (i1.const_mul ((R:ℝ) ^ 8)⁻¹).congr (ae_of_all _ fun η => ?_)
      simp only
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    refine ⟨?_, ?_⟩
    · rw [← integrable_norm_rpow_iff (hm R x).aestronglyMeasurable (by norm_num) (by norm_num)]
      refine i2.congr (ae_of_all _ fun η => ?_)
      simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat]
      rw [← (by decide : Even 4).pow_abs]
      exact_mod_cast (Real.rpow_natCast |u x η| 4).symm
    · refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [integral_const_mul, ← le_div_iff₀' (by positivity)] at h3
      refine h3.trans ?_
      have h4 : Real.exp (-(b / 2 * (lag L R x : ℝ) ^ (1/4 : ℝ))) ^ 2 =
          Real.exp (-(b * (lag L R x : ℝ) ^ (1/4 : ℝ))) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_max_right _ _), h4, div_eq_inv_mul, inv_pow, ← pow_mul]
      gcongr
      exact le_max_left _ _
  have hdecay (x : Site) : Real.exp (-(b / 2 * (lag L R x : ℝ) ^ (1/4 : ℝ))) ≤
      C₂ * ((1 + L) * R) ^ 4 * (Twist.weight x ^ 4)⁻¹ := by
    have h3 := hC₂ (lag L R x) (Nat.cast_nonneg _)
    have hw := Twist.weight_pos x
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have h4 : Twist.weight x ^ 4 ≤ (2 + (lag L R x : ℝ)) ^ 4 * ((1 + L) * R) ^ 4 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ hw.le ((weight_le_lag L R x).trans ?_) 4
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith
    calc _ ≤ Real.exp (-(b / 2 * (lag L R x : ℝ) ^ (1/4 : ℝ))) *
          ((2 + (lag L R x : ℝ)) ^ 4 * ((1 + L) * R) ^ 4) :=
          mul_le_mul_of_nonneg_left h4 (Real.exp_nonneg _)
      _ = ((2 + (lag L R x : ℝ)) ^ 4 * Real.exp (-(b / 2 * (lag L R x : ℝ) ^ (1/4 : ℝ)))) *
          ((1 + L) * R) ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
  have hsum : ∑ x ∈ Z, ∫ η, (K x η * u x η) ^ 2 ∂(shade E ν).toMeasure ≤ A / (R:ℝ) ^ 3 * (R:ℝ) ^ 3 := by
    rw [div_mul_cancel₀ _ (by positivity)]
    calc _ ≤ ∑ x ∈ Z, √κ * (√(max C₁ 0) * C₂) * (1 + L) ^ 4 * (Twist.weight x ^ 4)⁻¹ := by
          refine Finset.sum_le_sum fun x _ => ((weight_fourth hc.weight ht x (hu x).1).2.trans ?_)
          rw [mul_assoc, mul_assoc]
          refine mul_le_mul_of_nonneg_left ((hu x).2.trans ?_) (Real.sqrt_nonneg _)
          have h3 := mul_le_mul_of_nonneg_left (hdecay x) (by positivity :
            0 ≤ ((R:ℝ) ^ 4)⁻¹ * √(max C₁ 0))
          calc _ = ((R:ℝ) ^ 4)⁻¹ * √(max C₁ 0) *
                Real.exp (-(b / 2 * (lag L R x : ℝ) ^ (1/4 : ℝ))) := by ring
            _ ≤ _ := h3
            _ = _ := by
                field_simp
      _ ≤ A := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (Twist.summable_inv_four.sum_le_tsum _ fun x _ => by
            have := Twist.weight_pos x
            positivity) (by positivity)
  obtain ⟨h3, h4⟩ := h2.pair_le (Z := Z) (u := u) hc.weight (div_nonneg hc.nonneg hε.1.le) hR
    (by positivity : 0 ≤ A / (R:ℝ) ^ 3) (fun x _ => (weight_fourth hc.weight ht x (hu x).1).1) hsum
  exact ⟨h3, h4.trans (mul_le_mul_of_nonneg_right h1 (by positivity))⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
