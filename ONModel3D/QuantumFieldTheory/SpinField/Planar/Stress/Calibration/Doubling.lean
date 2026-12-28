module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Slow

/-!
# From a doubling interval to uniform slow variation

Control of the absolute difference relative to the starting value propagates to
each fixed power of two. Interchanging the endpoints then gives the other half
of a compact ratio interval.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {w : ℕ → ℝ}

/-- The one-interval estimate obtained from the free-box comparison. -/
def RelativeDoubling (w : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k, n ≤ k → k ≤ 2 * n →
    |w k - w n| ≤ ε * w n

theorem RelativeDoubling.pow (h : RelativeDoubling w)
    (hp : ∀ᶠ n in atTop, 0 < w n) (j : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k, n ≤ k → k ≤ 2 ^ j * n →
      |w k - w n| ≤ ε * w n := by
  induction j with
  | zero =>
    intro ε hε
    filter_upwards [hp] with n hn k hnk hk
    have : k = n := le_antisymm (by simpa using hk) hnk
    rw [this, sub_self, abs_zero]
    positivity
  | succ j ih =>
    intro ε hε
    let δ := min (ε / 3) 1
    have hδ : 0 < δ := by unfold δ; positivity
    have hδε : 3 * δ ≤ ε := by linarith [show δ ≤ ε / 3 from min_le_left _ _]
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h δ hδ)
    filter_upwards [hp, ih δ hδ, eventually_ge_atTop N] with n hn he hnN k hnk hk
    let m := 2 ^ j * n
    have hnm : n ≤ m := Nat.le_mul_of_pos_left _ (by positivity)
    by_cases hkm : k ≤ m
    · exact (he k hnk hkm).trans (mul_le_mul_of_nonneg_right (by linarith) hn.le)
    have hmk : m ≤ k := (lt_of_not_ge hkm).le
    have hk' : k ≤ 2 * m := by simpa only [m, pow_succ', mul_assoc] using hk
    have h₁ := hN m (hnN.trans hnm) k hmk hk'
    have h₂ := he m hnm le_rfl
    have h₃ : w m ≤ 2 * w n := by
      have hb := mul_le_mul_of_nonneg_right (show δ ≤ 1 from min_le_right _ _) hn.le
      linarith [le_abs_self (w m - w n)]
    calc
      _ ≤ |w k - w m| + |w m - w n| := abs_sub_le _ _ _
      _ ≤ δ * w m + δ * w n := add_le_add h₁ h₂
      _ ≤ δ * (2 * w n) + δ * w n :=
        add_le_add_left (mul_le_mul_of_nonneg_left h₃ hδ.le) _
      _ = (3 * δ) * w n := by ring
      _ ≤ ε * w n := mul_le_mul_of_nonneg_right hδε hn.le

/-- The one-sided estimate gives the full two-sided slow-variation convention. -/
theorem RelativeDoubling.slow (h : RelativeDoubling w)
    (hp : ∀ᶠ n in atTop, 0 < w n) : Slow w := by
  intro b d hb _ ε hε
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (max d b⁻¹) (by norm_num : (1 : ℝ) < 2)
  have hd := (le_max_left _ _).trans hj.le
  have hi := (le_max_right _ _).trans hj.le
  let δ := min (ε / 3) (1 / 2)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : 2 * δ < ε := by linarith [show δ ≤ ε / 3 from min_le_left _ _]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.pow hp j δ hδ)
  have ht : Tendsto (fun n : ℕ => b * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hb
  filter_upwards [hp, eventually_ge_atTop N, ht.eventually (eventually_ge_atTop (N : ℝ))]
    with n hn hnN hn' k hk₁ hk₂
  have hk : N ≤ k := by exact_mod_cast hn'.trans hk₁
  rw [div_sub_one (hn.ne'), abs_div, abs_of_pos hn, div_lt_iff₀ hn]
  rcases le_total n k with hnk | hkn
  · have hk' : k ≤ 2 ^ j * n := by
      exact_mod_cast hk₂.trans (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n))
    exact (hN n hnN k hnk hk').trans_lt (mul_lt_mul_of_pos_right (by linarith) hn)
  · have hn'' : n ≤ 2 ^ j * k := by
      have h' : b⁻¹ * (b * (n : ℝ)) ≤ (2 : ℝ) ^ j * k :=
        mul_le_mul hi hk₁ (by positivity) (by positivity)
      rw [inv_mul_cancel_left₀ hb.ne'] at h'
      exact_mod_cast h'
    have hw := hN k hk n hkn hn''
    have hkw : w k ≤ 2 * w n := by
      have hnkp : 0 ≤ w k := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hw) hδ
      have h₁ := mul_le_mul_of_nonneg_right (show δ ≤ 1 / 2 from min_le_right _ _) hnkp
      linarith [neg_le_abs (w n - w k)]
    rw [abs_sub_comm]
    calc
      _ ≤ δ * w k := hw
      _ ≤ δ * (2 * w n) := mul_le_mul_of_nonneg_left hkw hδ.le
      _ = 2 * δ * w n := by ring
      _ < ε * w n := mul_lt_mul_of_pos_right he hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
