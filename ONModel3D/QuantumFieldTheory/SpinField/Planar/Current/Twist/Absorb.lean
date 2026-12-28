module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Comparison
import Mathlib.Tactic.FieldSimp

/-! The pressure test can be taken at any smaller radius. A bounded
multiplicative gap between tests suffices for a bound at every positive
integer radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist

open NonGaussian Threshold

/-- Comparison of two aligned lengths on the same transverse section. -/
def EndComparison : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ R : ℕ, 16 ≤ R → endCost R ≤ A * standardCurvature (R / 8)

/-- The free section contributes at most its area times the bulk gain. -/
def WidthComparison : Prop :=
  ∀ R : ℕ, 1 ≤ R → ∀ μ : ℝ, 0 < μ → sectionGain R μ ≤ (8 * R + 1 : ℝ) ^ 2 * pressure μ

variable {c A C : ℝ} {R s : ℕ}

/-- The loss on the pressure term is linear in the ratio of the radii.
The previous curvature has a quadratic discount. -/
theorem price (hR : 1 ≤ R) (hs : 1 ≤ s) (hc : 0 < c)
    (he : endCost R ≤ A * standardCurvature (R / 8))
    (hp : (s : ℝ) ^ 3 * pressure (c / s) ≤ C)
    (ht : (R * (c / s)) ^ 2 * standardCurvature R / 2 ≤
      endCost R + 162 * (R : ℝ) ^ 3 * pressure (c / s)) :
    standardCurvature R ≤
      2 * A / c ^ 2 * ((s : ℝ) / R) ^ 2 * standardCurvature (R / 8) +
        324 * C / c ^ 2 * ((R : ℝ) / s) := by
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have h := (le_div_iff₀' (show 0 < (s : ℝ) ^ 3 by positivity)).mpr hp
  apply le_of_mul_le_mul_left _ (show 0 < (R * (c / s)) ^ 2 / 2 by positivity)
  rw [div_mul_eq_mul_div]
  refine (ht.trans (add_le_add he (mul_le_mul_of_nonneg_left h
    (show 0 ≤ 162 * (R : ℝ) ^ 3 by positivity)))).trans_eq ?_
  field_simp
  ring

/-- A single shrink factor gives a contraction for any test below
the selected inner scale. -/
theorem contraction (hA : 0 < A) (hc : 0 < c) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ R s : ℕ, 1 ≤ s → L * s ≤ R →
      2 * A / c ^ 2 * ((s : ℝ) / R) ^ 2 ≤ 1 / 2 := by
  obtain ⟨L, hL⟩ := exists_nat_gt (max 1 (4 * A / c ^ 2))
  have h₁ : (1 : ℝ) ≤ L := (le_max_left ..).trans hL.le
  have h₂ : 4 * A / c ^ 2 ≤ L := (le_max_right ..).trans hL.le
  have h₀ : 0 < (L : ℝ) := zero_lt_one.trans_le h₁
  have hL' := Nat.one_le_cast.mp h₁
  refine ⟨L, hL', fun R s hs hR => ?_⟩
  have hrs : s ≤ R := (Nat.le_mul_of_pos_left _ hL').trans hR
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr (hs.trans hrs)
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hu : (s : ℝ) / R ≤ 1 / L := by
    rw [div_le_div_iff₀ hr h₀, one_mul, mul_comm]
    exact_mod_cast hR
  have hs₁ := (div_le_one hr).mpr (Nat.cast_le.mpr hrs)
  have hu' := (pow_le_of_le_one (div_nonneg hs'.le hr.le) hs₁
    (by decide : (2 : ℕ) ≠ 0)).trans hu
  refine (mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ 2 * A / c ^ 2)).trans ?_
  rw [← mul_div_assoc, mul_one, div_le_iff₀ h₀]
  rw [div_eq_mul_inv] at h₂
  rw [div_eq_mul_inv (2 * A)]
  linarith only [h₂]

/-- The bare estimate pays for all initial radii. -/
theorem bounded_of_step {N : ℕ} {D : ℝ} (hD : 0 < D)
    (ht : ∀ R : ℕ, N ≤ R → 16 ≤ R →
      standardCurvature R ≤ 1 / 2 * standardCurvature (R / 8) + D) :
    BoundedTwist := by
  let M := max (2 * D) (81 / 2 * betaChi * (N + 16 : ℝ))
  have hd : 2 * D ≤ M := le_max_left ..
  refine ⟨M, (by positivity : 0 < 2 * D).trans_le hd, ?_⟩
  intro R
  induction R using Nat.strong_induction_on with
  | ind R ih =>
    intro hR
    by_cases hr : N ≤ R ∧ 16 ≤ R
    · have hs := ih (R / 8) (by omega) (by omega)
      linarith only [ht R hr.1 hr.2, hs, hd]
    · have hh : (R : ℝ) ≤ N + 16 := by exact_mod_cast (show R ≤ N + 16 by omega)
      have hb := betaChi_pos
      exact (standard_le_linear hR).trans ((mul_le_mul_of_nonneg_left hh
        (by positivity : 0 ≤ 81 / 2 * betaChi)).trans (le_max_right ..))

/-- A tested radius need only be within a fixed factor of the requested
one. Its choice is independent of the earlier curvature values. -/
theorem bounded_of_pressure (he : EndComparison)
    (ht : ∀ R : ℕ, 16 ≤ R → ∀ μ : ℝ, 0 < μ →
      (R * μ) ^ 2 * standardCurvature R / 2 ≤ endCost R + 162 * (R : ℝ) ^ 3 * pressure μ)
    (hc : 0 < c) (hC : 0 < C) {k J : ℕ} (hJ : 1 ≤ J)
    (hp : ∀ s : ℕ, k ≤ s → ∃ t : ℕ, 1 ≤ t ∧ t ≤ s ∧ s ≤ J * t ∧
      (t : ℝ) ^ 3 * pressure (c / t) ≤ C) : BoundedTwist := by
  obtain ⟨A, hA, ha⟩ := he
  obtain ⟨L, hL, hl⟩ := contraction hA hc
  refine bounded_of_step (N := k * L) (D := 324 * C / c ^ 2 * (2 * L * J))
    (by positivity) fun R hR hr => ?_
  let s := R / L
  have hs : k ≤ s := (Nat.le_div_iff_mul_le hL).mpr hR
  obtain ⟨t, ht₀, hts, hjt, hg⟩ := hp s hs
  have hlt : L * t ≤ R := (Nat.mul_le_mul_left L hts).trans (Nat.mul_div_le R L)
  have hu : R ≤ 2 * L * J * t := by
    have h₁ : R < L * (s + 1) := Nat.lt_mul_div_succ R hL
    have h₂ : s + 1 ≤ J * t + J * t := by omega
    exact h₁.le.trans ((Nat.mul_le_mul_left L h₂).trans_eq (by ring))
  have htr : 0 < (t : ℝ) := Nat.cast_pos.mpr ht₀
  have hub : (R : ℝ) / t ≤ 2 * L * J := by
    rw [div_le_iff₀ htr]
    exact_mod_cast hu
  refine (price (by omega : 1 ≤ R) ht₀ hc (ha R hr) hg (ht R hr _ (div_pos hc htr))).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right (hl R t ht₀ hlt) (standard_nonneg _))
    (mul_le_mul_of_nonneg_left hub (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist
end
