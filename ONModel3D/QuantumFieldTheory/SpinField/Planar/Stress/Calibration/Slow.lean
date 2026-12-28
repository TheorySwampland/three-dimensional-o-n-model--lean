module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition.Template
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Slow variation of the two measured calibration factors

The estimates use the relative error on a single doubling interval. Iterating
from any sufficiently large integer retains a bound at every integer radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {w : ℕ → ℝ} {δ : ℝ}

/-- On a single interval the reciprocal ratio is eventually at most `2 ^ δ`. -/
theorem Slow.backward (hs : Slow w) (hp : ∀ n, 0 < w n) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ k, n ≤ k → k ≤ 2 * n → w n ≤ (2 : ℝ) ^ δ * w k := by
  have hε : 0 < (2 : ℝ) ^ δ - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hs (1 / 2) 1 (by norm_num) (by norm_num) _ hε)
  filter_upwards [eventually_ge_atTop N] with n hn k hnk hk
  have h₁ : (1 / 2 : ℝ) * k ≤ (n : ℝ) := by
    have : (k : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hk
    linarith
  have h₂ : (n : ℝ) ≤ 1 * (k : ℝ) := by simpa using Nat.cast_le (α := ℝ) |>.2 hnk
  have h := (abs_lt.mp (hN k (hn.trans hnk) n h₁ h₂)).2
  exact (div_le_iff₀ (hp k)).mp (by linarith)

/-- The lower Potter bound in a form avoiding division by either index. -/
theorem Slow.potter_lower (hs : Slow w) (hp : ∀ n, 0 < w n) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ k, n ≤ k →
      w n * (n : ℝ) ^ δ ≤ 2 ^ δ * (w k * (k : ℝ) ^ δ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.backward hp hδ)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hn0 k hnk
  generalize he : k - n = d
  induction d using Nat.strong_induction_on generalizing n with
  | ind d ih =>
    by_cases h : k ≤ 2 * n
    · calc
        _ ≤ (2 ^ δ * w k) * (k : ℝ) ^ δ :=
          mul_le_mul (hN n hn k hnk h)
            (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnk) hδ.le)
            (by positivity) (by have := hp k; positivity)
        _ = _ := mul_assoc _ _ _
    · calc
        _ ≤ (2 ^ δ * w (2 * n)) * (n : ℝ) ^ δ :=
          mul_le_mul_of_nonneg_right (hN n hn _ (by omega) le_rfl) (by positivity)
        _ = w (2 * n) * ((2 * n : ℕ) : ℝ) ^ δ := by
          rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity)]
          ring
        _ ≤ _ := ih (k - 2 * n) (by omega) (2 * n) (by omega) (by omega) (by omega) rfl

/-- A fixed negative power divided by a positive slowly varying factor tends to zero. -/
theorem Slow.tendsto_rpow_neg_div (hs : Slow w) (hp : ∀ n, 0 < w n) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-δ) / w n) atTop (𝓝 0) := by
  let e := δ / 2
  have he : 0 < e := by unfold e; positivity
  obtain ⟨m, hm, hm0⟩ := ((hs.potter_lower hp he).and (eventually_gt_atTop 0)).exists
  let C := (2 : ℝ) ^ e / (w m * (m : ℝ) ^ e)
  have hlim : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-e)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop he).comp tendsto_natCast_atTop_atTop).const_mul C
  refine squeeze_zero' (.of_forall fun n => by have := hp n; positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop m] with n hn
  have hmn : 0 < (n : ℝ) := by exact_mod_cast hm0.trans_le hn
  have hC : 1 ≤ C * w n * (n : ℝ) ^ e := by
    have hmpos : 0 < w m * (m : ℝ) ^ e := by have := hp m; positivity
    unfold C
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hmpos, one_mul, mul_assoc]
    exact hm n hn
  rw [div_le_iff₀ (hp n)]
  calc
    (n : ℝ) ^ (-δ) ≤ C * w n * (n : ℝ) ^ e * (n : ℝ) ^ (-δ) :=
      le_mul_of_one_le_left (by positivity) hC
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hmn, show e + -δ = -e by unfold e; ring]
      ring

/-- Changing any finite initial segment preserves slow variation. -/
theorem Slow.congr {u : ℕ → ℝ} (hs : Slow w) (h : w =ᶠ[atTop] u) : Slow u := by
  intro b d hb hbd ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have ht : Tendsto (fun n : ℕ => b * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hb
  filter_upwards [hs b d hb hbd ε hε, h, ht.eventually (eventually_ge_atTop (N : ℝ))]
    with n hn en hn' k h₁ h₂
  have hk : N ≤ k := by exact_mod_cast hn'.trans h₁
  rw [← en, ← hN k hk]
  exact hn k h₁ h₂

/-- The uniform bound on compact ratio intervals is invariant under reciprocals. -/
theorem Slow.inv (hs : Slow w) : Slow (fun n => (w n)⁻¹) := by
  intro b d hb hbd ε hε
  have hd := hb.trans hbd
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hs d⁻¹ b⁻¹ (inv_pos.mpr hd) ((inv_lt_inv₀ hd hb).2 hbd) ε hε)
  have ht : Tendsto (fun n : ℕ => b * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hb
  filter_upwards [ht.eventually (eventually_ge_atTop (N : ℝ))] with n hn k h₁ h₂
  have hk : N ≤ k := by exact_mod_cast hn.trans h₁
  rw [inv_div_inv]
  exact hN k hk n ((inv_mul_le_iff₀ hd).2 h₂) ((le_inv_mul_iff₀ hb).2 h₁)

/-- Both directions of the Potter bound use the same exponent and constant. -/
theorem Slow.potter_upper (hs : Slow w) (hp : ∀ n, 0 < w n) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ k, n ≤ k →
      w k * (n : ℝ) ^ δ ≤ 2 ^ δ * (w n * (k : ℝ) ^ δ) := by
  filter_upwards [hs.inv.potter_lower (fun n => inv_pos.mpr (hp n)) hδ]
    with n hn k hnk
  have h := hn k hnk
  rw [inv_mul_eq_div, inv_mul_eq_div, ← mul_div_assoc, div_le_div_iff₀ (hp n) (hp k)] at h
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h

/-- A fixed negative power multiplied by a positive slowly varying factor tends to zero. -/
theorem Slow.tendsto_rpow_neg_mul (hs : Slow w) (hp : ∀ n, 0 < w n) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-δ) * w n) atTop (𝓝 0) := by
  simpa only [div_inv_eq_mul] using hs.inv.tendsto_rpow_neg_div (fun n => inv_pos.mpr (hp n)) hδ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
